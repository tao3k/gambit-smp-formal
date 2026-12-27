/*
 * CBMC PSO Weak-Memory Verification Model:
 *   1. Fused C Stream Copy (`%io-c-fd-copy-nb!`):
 *      - Exact byte conservation across partial write + dst EAGAIN
 *      - Dual-FD Dekker under PSO: dst w_gen snapshotted BEFORE write(), src r_gen BEFORE read()
 *   2. Fused UDP Dekker under PSO (`recvfrom`/`sendto` snapshot gen BEFORE syscall)
 *   3. Immutable IPv4 Peer-Cache Release/Acquire Zero-Tear under PSO
 *   4. Buffered Writer Partial-Flush Compaction Byte Conservation
 *
 * Negative Mutants (all 6 must be caught by CBMC with exit code 10):
 *   MUTANT_1: Fused copy reads new src chunk before draining rem_len (loses bytes!)
 *   MUTANT_2: Fused copy snapshots dst w_gen AFTER EAGAIN instead of BEFORE (lost write edge!)
 *   MUTANT_3: Fused copy drops seq_cst fence between dst has_waiter=1 and w_gen load (PSO lost edge!)
 *   MUTANT_4: Fused UDP snapshots r_gen AFTER recvfrom EAGAIN instead of BEFORE (lost UDP edge!)
 *   MUTANT_5: Peer-cache drops release/acquire fence before publishing pointer (torn read under PSO!)
 *   MUTANT_6: Buffered writer partial flush resets len=0 instead of compacting rem bytes (data loss!)
 */

#include <assert.h>
#include <stdbool.h>

extern void __CPROVER_fence(const char *, ...);
extern void __CPROVER_assume(bool);

static void fence_seq_cst(void) {
  __CPROVER_fence("WWfence", "RRfence", "RWfence", "WRfence");
}

/* ---- 1. Dual-FD Dekker (dst write EAGAIN under PSO) ---- */
static int g_dst_ready = 0;
static int g_dst_wgen = 0;
static int g_dst_has_waiter = 0;
static int g_dst_poller_saw = 0;
static int g_dst_fiber_saw = 0;
static int g_dst_poller_done = 0;

static void dst_poller(void) {
  g_dst_ready = 1;
  fence_seq_cst(); /* OS kernel: socket writable happens-before kevent */
  g_dst_wgen = 1;
  fence_seq_cst();
  g_dst_poller_saw = g_dst_has_waiter;
  fence_seq_cst();
  g_dst_poller_done = 1;
}

/* ---- 2. Fused UDP Dekker under PSO ---- */
static int g_udp_ready = 0;
static int g_udp_rgen = 0;
static int g_udp_has_waiter = 0;
static int g_udp_poller_saw = 0;
static int g_udp_fiber_saw = 0;
static int g_udp_poller_done = 0;

static void udp_poller(void) {
  g_udp_ready = 1;
  fence_seq_cst();
  g_udp_rgen = 1;
  fence_seq_cst();
  g_udp_poller_saw = g_udp_has_waiter;
  fence_seq_cst();
  g_udp_poller_done = 1;
}

/* ---- 3. Immutable Peer-Cache Release/Acquire Zero-Tear under PSO ---- */
static int g_cache_ip = 0;
static int g_cache_ptr = 0;
static int g_reader_saw_ptr = 0;
static int g_reader_saw_ip = 0;
static int g_reader_done = 0;

static void cache_reader(void) {
  int p = g_cache_ptr;
#ifndef MUTANT_5
  fence_seq_cst(); /* acquire */
#endif
  if (p == 1) {
    g_reader_saw_ptr = 1;
    g_reader_saw_ip = g_cache_ip;
  }
  fence_seq_cst();
  g_reader_done = 1;
}

int main(void) {
  /* Verify 1a: Fused copy byte conservation on partial write + dst EAGAIN */
  int bytes_read = 0, bytes_written = 0, rem_len = 0;
  /* Chunk 1: read 64 bytes, write 24, EAGAIN leaves 40 */
  bytes_read += 64;
  rem_len = 64;
  bytes_written += 24;
  rem_len -= 24;
#ifdef MUTANT_1
  /* Bug: overwrites buffer with new read before draining rem_len == 40 */
  bytes_read += 64;
  rem_len = 64;
#else
  /* Drain remaining 40 bytes before next read */
  bytes_written += rem_len;
  rem_len = 0;
#endif
  assert(bytes_read == bytes_written + rem_len);

  /* Verify 1b: Fused copy dst write EAGAIN Dekker under PSO */
  int seen_wgen = 0;
__CPROVER_ASYNC_1:
  dst_poller();
#ifndef MUTANT_2
  seen_wgen = g_dst_wgen; /* snapshot BEFORE write() */
  fence_seq_cst();
#endif
  int dst_ok = g_dst_ready;
#ifdef MUTANT_2
  seen_wgen = g_dst_wgen; /* bug: snapshot AFTER EAGAIN */
#endif
  if (!dst_ok) {
    g_dst_has_waiter = 1;
#ifndef MUTANT_3
    fence_seq_cst();
#endif
    if (g_dst_wgen != seen_wgen) {
      g_dst_fiber_saw = 1;
    }
  } else {
    g_dst_fiber_saw = 1;
  }
  __CPROVER_assume(g_dst_poller_done == 1);
  assert(g_dst_fiber_saw == 1 || g_dst_poller_saw == 1);

  /* Verify 2: Fused UDP recvfrom Dekker under PSO */
  int seen_rgen = 0;
__CPROVER_ASYNC_2:
  udp_poller();
#ifndef MUTANT_4
  seen_rgen = g_udp_rgen; /* snapshot BEFORE recvfrom() */
  fence_seq_cst();
#endif
  int udp_ok = g_udp_ready;
#ifdef MUTANT_4
  seen_rgen = g_udp_rgen; /* bug: snapshot AFTER EAGAIN */
#endif
  if (!udp_ok) {
    g_udp_has_waiter = 1;
    fence_seq_cst();
    if (g_udp_rgen != seen_rgen) {
      g_udp_fiber_saw = 1;
    }
  } else {
    g_udp_fiber_saw = 1;
  }
  __CPROVER_assume(g_udp_poller_done == 1);
  assert(g_udp_fiber_saw == 1 || g_udp_poller_saw == 1);

  /* Verify 3: Immutable peer-cache release/acquire zero-tear under PSO */
__CPROVER_ASYNC_3:
  cache_reader();
  g_cache_ip = 0x7f000001;
#ifndef MUTANT_5
  fence_seq_cst(); /* release */
#endif
  g_cache_ptr = 1;
  __CPROVER_assume(g_reader_done == 1);
  assert(!g_reader_saw_ptr || g_reader_saw_ip == 0x7f000001);

  /* Verify 4: Buffered writer partial flush compaction conservation */
  int submitted = 100;
  int flushed = 37;
#ifdef MUTANT_6
  int buffered = 0; /* bug: drops remaining 63 bytes */
#else
  int buffered = submitted - flushed;
#endif
  assert(flushed + buffered == submitted);

  return 0;
}
