/*
 * protocol (runtime / runtime):
 * CBMC PSO Memory-Model & Mutant-Kill Verification of Packed 64-Bit r_state
 * Byte-Credit Readiness & Epoch-Guarded Zero-EAGAIN Skip
 * (Zero pointer arguments for sound CBMC --mm pso concurrency verification.)
 */

#include <stdint.h>
#include <assert.h>

#ifndef MUTANT
#define MUTANT 0
#endif

#define AVAIL_UNKNOWN  0xFFFFFFFFu
#define FD_BYTE_STREAM 1u
#define FD_EOF_SEEN    2u

/* Pure scalar helper for low-32 wrap + avail pack */
static inline uint64_t bump_pack(uint64_t cur, uint32_t new_avail) {
#if MUTANT == 4
  /* BUG: 64-bit add without low-32 wrap mask carries into avail bit 32 */
  return (((cur + 4ULL) & ~1ULL) | 2ULL) | (((uint64_t)new_avail) << 32);
#else
  uint32_t low = (uint32_t)cur;
  uint32_t next_low = ((low + 4u) & ~1u) | 2u;
  return (((uint64_t)new_avail) << 32) | (uint64_t)next_low;
#endif
}

static inline uint64_t clear_ready_pack(uint64_t cur, int seen_gen) {
  if (((int)((cur >> 2) & 0x3fffffffULL)) != seen_gen || (cur & 2ULL) == 0ULL) return cur;
#if MUTANT == 5
  /* BUG: forgets to clear high-32 avail when clearing ready bit */
  return cur & ~2ULL;
#else
  return (cur & 0xFFFFFFFFULL) & ~2ULL;
#endif
}

static inline uint64_t consume_read_pack(uint64_t cur, int seen_gen, int n) {
  if (seen_gen < 0 || n <= 0) return cur;
#if MUTANT != 1
  if (((int)((cur >> 2) & 0x3fffffffULL)) != seen_gen) return cur;
#endif
  uint32_t av = (uint32_t)(cur >> 32);
  if (av == AVAIL_UNKNOWN || av == 0u) return cur;
#if MUTANT == 8
  /* BUG: clears ready even on partial read (n < av) */
  return (cur & 0xFFFFFFFFULL) & ~2ULL;
#else
  if ((uint64_t)n >= (uint64_t)av) {
    return (cur & 0xFFFFFFFFULL) & ~2ULL;
  } else {
    uint32_t rem = av - (uint32_t)n;
    return (((uint64_t)rem) << 32) | (cur & 0xFFFFFFFFULL);
  }
#endif
}

/* --- Test 1: Concurrent reader consume_read vs kqueue_harvest (Mutant 1) --- */
static uint64_t t1_rstate;
static uint8_t t1_armed;
static int t1_done;

static void t1_harvester(void) {
  __CPROVER_atomic_begin();
  t1_rstate = bump_pack(t1_rstate, 64u);
  __CPROVER_atomic_end();
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  t1_done = 1;
}

static void test_consume_vs_harvest_race(void) {
  t1_rstate = (64ULL << 32) | (1ULL << 2) | 2ULL; /* gen=1, ready=1, avail=64 */
  t1_armed = 1u;
  t1_done = 0;
  uint64_t s0 = t1_rstate;
  int seen = (int)((s0 >> 2) & 0x3fffffffULL);
  int rdy = ((t1_armed & 1u) == 0u) ? 1 : (int)((s0 >> 1) & 1ULL);
  assert(rdy == 1 && seen == 1);
  __CPROVER_ASYNC_1: t1_harvester();
  /* Reader finished reading Packet 1 (64B) at seen=1: atomic CAS consume_read */
  __CPROVER_atomic_begin();
  t1_rstate = consume_read_pack(t1_rstate, seen, 64);
  __CPROVER_atomic_end();
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  if (t1_done) {
    uint64_t s = t1_rstate;
    assert(((s >> 2) & 0x3fffffffULL) == 2ULL);
    assert((s & 2ULL) == 2ULL);
    assert((uint32_t)(s >> 32) == 64u);
  }
}

/* --- Test 2: Dekker Zero-Lost-Wakeup under PSO (Mutant 6) --- */
static uint64_t t2_rstate;
static int t2_slot_waiter;
static int t2_parked;
static int t2_woken;
static int t2_harv_done;

static void t2_harvester(void) {
  int had_w = 0;
  __CPROVER_atomic_begin();
  uint64_t cur = t2_rstate;
  had_w = (int)(cur & 1ULL);
  t2_rstate = bump_pack(cur, 64u);
  __CPROVER_atomic_end();
#if MUTANT != 6
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
#endif
  if (had_w && t2_slot_waiter) {
    t2_woken = 1;
  }
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
  t2_harv_done = 1;
}

static void test_dekker_skip_park_pso(void) {
  t2_rstate = (1ULL << 2); /* gen=1, ready=0, avail=0 */
  t2_slot_waiter = 0;
  t2_parked = 0;
  t2_woken = 0;
  t2_harv_done = 0;
  int seen = (int)((t2_rstate >> 2) & 0x3fffffffULL);
  int rdy = (int)((t2_rstate >> 1) & 1ULL);
  assert(rdy == 0 && seen == 1);
  __CPROVER_ASYNC_2: t2_harvester();
  /* Dekker: publish slot_waiter BEFORE atomic fetch_or(has_waiter) */
  t2_slot_waiter = 1;
#if MUTANT != 6
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
#endif
  int g = 0;
  __CPROVER_atomic_begin();
  uint64_t old = t2_rstate;
  t2_rstate = old | 1ULL;
  g = (int)((old >> 2) & 0x3fffffffULL);
  __CPROVER_atomic_end();
#if MUTANT != 6
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
#endif
  if (g == seen) {
    t2_parked = 1;
  } else {
    t2_slot_waiter = 0;
  }
  if (t2_harv_done && t2_parked) {
    __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
    assert(t2_woken == 1);
  }
}

/* --- Test 3: Sticky EOF, non-stream, low-32 wrap, clear_ready_at, disarm, partial read (Mutants 2,3,4,5,7,8) --- */
static void test_protocol_invariants(void) {
  /* Mutant 2: EV_EOF sticky latch prevents finite credit on subsequent event */
  uint8_t fl2 = FD_BYTE_STREAM;
  int ev_eof = 1;
  uint32_t a_eof = AVAIL_UNKNOWN;
  if (ev_eof) {
#if MUTANT != 2
    fl2 |= FD_EOF_SEEN;
#endif
  }
  assert(a_eof == AVAIL_UNKNOWN);
  uint32_t a_after = AVAIL_UNKNOWN;
  if ((fl2 & (FD_BYTE_STREAM | FD_EOF_SEEN)) == FD_BYTE_STREAM) a_after = 64u;
  assert(a_after == AVAIL_UNKNOWN);

  /* Mutant 3: Non-byte-stream (UDP/listener) never gets finite credit */
  uint8_t fl3 = 0u;
  uint32_t a_udp = AVAIL_UNKNOWN;
#if MUTANT == 3
  if ((fl3 & FD_EOF_SEEN) == 0u) a_udp = 64u;
#else
  if ((fl3 & (FD_BYTE_STREAM | FD_EOF_SEEN)) == FD_BYTE_STREAM) a_udp = 64u;
#endif
  assert(a_udp == AVAIL_UNKNOWN);

  /* Mutant 4: 30-bit gen wrap (0x3fffffff -> 0) never corrupts high-32 avail */
  uint64_t r4 = (0ULL << 32) | (0x3fffffffULL << 2) | 2ULL;
  r4 = bump_pack(r4, 0u);
  assert(((r4 >> 2) & 0x3fffffffULL) == 0ULL);
  assert((uint32_t)(r4 >> 32) == 0u);
  assert((r4 & 2ULL) == 2ULL);

  /* Mutant 5: clear_ready_at clears BOTH ready bit and high-32 avail */
  uint64_t r5 = (64ULL << 32) | (3ULL << 2) | 2ULL;
  r5 = clear_ready_pack(r5, 3);
  assert((r5 & 2ULL) == 0ULL);
  assert((uint32_t)(r5 >> 32) == 0u);

  /* Mutant 7: disarm_reset clears fd_flags (EOF_SEEN + BYTE_STREAM) for safe FD recycle */
  uint64_t r7 = (1ULL << 2);
  uint8_t fl7 = FD_BYTE_STREAM | FD_EOF_SEEN;
  uint8_t arm7 = 1u;
  arm7 = 0u;
#if MUTANT != 7
  fl7 = 0u;
#endif
  r7 |= (((uint64_t)AVAIL_UNKNOWN) << 32) | 2ULL;
  assert(fl7 == 0u && arm7 == 0u && (r7 & 2ULL) == 2ULL && (uint32_t)(r7 >> 32) == AVAIL_UNKNOWN);

  /* Mutant 8: partial read (n < avail) preserves ready=1 and exact remaining credit */
  uint64_t r8 = (64ULL << 32) | (5ULL << 2) | 2ULL;
  r8 = consume_read_pack(r8, 5, 24);
  assert((r8 & 2ULL) == 2ULL);
  assert((uint32_t)(r8 >> 32) == 40u);
  r8 = consume_read_pack(r8, 5, 40);
  assert((r8 & 2ULL) == 0ULL);
  assert((uint32_t)(r8 >> 32) == 0u);
}

int main(void) {
  test_protocol_invariants();
  test_consume_vs_harvest_race();
  test_dekker_skip_park_pso();
  return 0;
}
