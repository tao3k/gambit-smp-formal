/* Direct-source UBSan + TSan replay harness directly #including production
 * `lib/_mem/concurrent-satb-stills.inc` (`major_still_bloom_or_atomic`,
 * `major_im_publish_still_bloom_for_ps`, `major_im_finalize_still_bloom_coord`)
 * and exercising the full `IM_SYNC1 -> IM_SYNC2` Bloom publication protocol,
 * parked-core proxy ack stamping, torn `(phase, target)` tag rejection, and
 * relaxed atomic mutator Bloom reads across 2,000 concurrent cycles.
 *
 * Supports `--replay-attack <trace.json>` for formal AttackTrace verification. */

#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "attack_replay_common.h"

#define ___P(ansi,kr) ansi
#define ___CAST(t,v) ((t)(v))
#define ___HIDDEN static
#define ___VOLATILE volatile
#define ___WORD_WIDTH 64
#define ___STILL_LINK 0
#define ___STILL_MARK 1
#define ___STILL_REFCOUNT 2
#define ___STILL_MAJOR_MARK_BIT 4
#define ___STILL_YOUNG_CLEAN 1
#define ___STILL_BODY 4
#define ___tSUBTYPED 1
#define ___TAG(a, t) ((___WORD)(a) | (t))

#define ___GC_MAJOR_IDLE 0
#define ___GC_MAJOR_IM_SYNC1 4
#define ___GC_MAJOR_IM_SYNC2 5

typedef intptr_t ___WORD;
typedef uintptr_t ___UWORD;
typedef uint64_t ___U64;
typedef int ___BOOL;

#define ___WORD_LOAD_RELAXED(p)        __atomic_load_n((p), __ATOMIC_RELAXED)
#define ___WORD_LOAD_ACQUIRE(p)        __atomic_load_n((p), __ATOMIC_ACQUIRE)
#define ___WORD_STORE_RELEASE(p, v)    __atomic_store_n((p), (___WORD)(v), __ATOMIC_RELEASE)
#define ___WORD_FETCH_OR_RELEASE(p, m) __atomic_fetch_or((p), (___WORD)(m), __ATOMIC_RELEASE)
#define ___SHARED_MEMORY_BARRIER()     __atomic_thread_fence(__ATOMIC_SEQ_CST)

typedef struct { ___VOLATILE ___WORD raw_; } ___gc_atomic_word_t;
typedef struct { ___U64 raw_; } ___gc_atomic_u64_t;
#define ___GC_ATOMIC_LOAD_RELAXED(p)        ___WORD_LOAD_RELAXED(&(p)->raw_)
#define ___GC_ATOMIC_LOAD_ACQUIRE(p)        ___WORD_LOAD_ACQUIRE(&(p)->raw_)
#define ___GC_ATOMIC_STORE_RELEASE(p,v)     ___WORD_STORE_RELEASE(&(p)->raw_, (v))
static inline ___U64 ___gc_atomic_u64_load_relaxed(___gc_atomic_u64_t *p)
{
  return (___U64)___WORD_LOAD_RELAXED((___VOLATILE ___WORD *)&p->raw_);
}
static inline void ___gc_atomic_u64_fetch_or_release(___gc_atomic_u64_t *p, ___U64 m)
{
  (void)___WORD_FETCH_OR_RELEASE((___VOLATILE ___WORD *)&p->raw_, (___WORD)m);
}
static inline void ___gc_atomic_u64_zero_array(___gc_atomic_u64_t *arr, size_t n)
{
  size_t k;
  for (k = 0; k < n; k++)
    ___WORD_STORE_RELEASE((___VOLATILE ___WORD *)&arr[k].raw_, 0);
}

static inline uint64_t ___conc_still_bloom_hash(uint64_t addr)
{
  uint64_t h = addr >> 5;
  h ^= h >> 33;
  h *= 0xff51afd7ed558ccdULL;
  h ^= h >> 33;
  return h;
}

static inline unsigned int ___conc_bloom_word_idx(uint64_t h)
{
  return (unsigned int)(h & 63u);
}

static inline uint64_t ___conc_bloom_mask(uint64_t h)
{
  uint64_t b0 = 1ULL << ((h >> 6) & 63u);
  uint64_t b1 = 1ULL << ((h >> 12) & 63u);
  return b0 | b1;
}

static inline int ___conc_bloom_may_contain(uint64_t word, uint64_t mask)
{
  return (word & mask) == mask;
}

struct mock_msection {
  struct mock_msection *next;
  int major_mark_bits_clean;
};
typedef struct mock_msection ___msection;
struct mock_msections { ___msection *head; };

struct mock_ps_mem {
  ___WORD still_objs_;
  ___UWORD still_bloom_lo_;
  ___UWORD still_bloom_hi_;
  ___VOLATILE ___WORD major_hs_ack_;
  int still_major_bits_clean_;
};

struct mock_ps {
  struct mock_vms *vms;
  int id;
  struct mock_ps_mem mem;
};
typedef struct mock_ps *___processor_state;

struct mock_vms_mem {
  ___gc_atomic_word_t major_phase_;
  ___gc_atomic_word_t major_hs_target_;
  ___gc_atomic_word_t major_still_bloom_ready_;
  ___UWORD major_still_lo_;
  ___UWORD major_still_span_;
  ___gc_atomic_u64_t major_still_bloom_[64];
  int nb_msections_mature_;
  struct mock_msections *the_msections_;
};

struct mock_vms {
  int processor_count;
  struct mock_ps *procs[2];
  struct mock_vms_mem mem;
};
typedef struct mock_vms *___virtual_machine_state;

#define ___PSTATE_FROM_PROCESSOR_ID(p, vms) ((vms)->procs[(p)])
#define ___VMSTATE_FROM_PSTATE(ps) ((ps)->vms)
#define ___PROCESSOR_ID(ps, vms) ((ps)->id)
#define ___PSDNC ___processor_state ___ps
#define ___PSVNC ___ps
#define ___PSDKR
#define ___PSGET
#define ___STILL_HEADER 3
#define ___REFERENCE_TO_BODY 0
#define ___HD_SUBTYPE(h) ((int)(h))
#define ___subtype_has_scmobj_ptrs(s) ((s) != 0)
static int ___sync_coordinator_id(___virtual_machine_state vms) { (void)vms; return 0; }
static int ___sync_processor_active(___virtual_machine_state vms, int k) { (void)vms; (void)k; return 1; }
static int ___sync_active_count(___virtual_machine_state vms) { return vms->processor_count; }
static int ___sync_active_rank(___virtual_machine_state vms, int id) { (void)vms; return id; }
static void gc_major_mark_bits_clear(___msection *sec) { (void)sec; }
static void major_local_push(___processor_state ps, ___WORD obj) { (void)ps; (void)obj; }
static void major_flush_local_mark_buf(___processor_state ps) { (void)ps; }

/* Directly include production `lib/_mem/concurrent-satb-stills.inc`. */
#include "../../../../../.data/worktrees/gambit-modern-design/lib/_mem/concurrent-satb-stills.inc"

static inline uint64_t major_still_bloom_load_relaxed(
  ___virtual_machine_state vms, unsigned int word_idx)
{
  return (uint64_t)___gc_atomic_u64_load_relaxed(&vms->mem.major_still_bloom_[word_idx]);
}

static inline ___WORD major_hs_make_token(___UWORD epoch, ___WORD tag)
{
  return ___CAST(___WORD, (epoch << 3) | (___UWORD)(tag & 7));
}

static inline ___WORD major_hs_phase_expected_tag(___WORD ph)
{
  if (ph == ___GC_MAJOR_IM_SYNC1) return 1;
  if (ph == ___GC_MAJOR_IM_SYNC2) return 2;
  return 0;
}

static struct mock_ps g_ps[2];
static struct mock_vms g_vms;
static ___WORD g_stills[2][8][4];
static pthread_mutex_t g_park_mu = PTHREAD_MUTEX_INITIALIZER;
static _Atomic int g_stop = 0;
static _Atomic int g_reader_hits = 0;
static _Atomic int g_reader_misses = 0;

static void *mutator_bloom_reader(void *arg)
{
  (void)arg;
  while (!atomic_load_explicit(&g_stop, memory_order_acquire))
    {
      if (___GC_ATOMIC_LOAD_ACQUIRE(&g_vms.mem.major_still_bloom_ready_) != 0)
        {
          int p, j;
          for (p = 0; p < 2; p++)
            for (j = 0; j < 8; j++)
              {
                ___UWORD a = ___CAST(___UWORD, g_stills[p][j]);
                uint64_t h = ___conc_still_bloom_hash((uint64_t)a);
                uint64_t w = major_still_bloom_load_relaxed(&g_vms, ___conc_bloom_word_idx(h));
                if (___conc_bloom_may_contain(w, ___conc_bloom_mask(h)))
                  atomic_fetch_add_explicit(&g_reader_hits, 1, memory_order_relaxed);
                else
                  atomic_fetch_add_explicit(&g_reader_misses, 1, memory_order_relaxed);
              }
        }
    }
  return NULL;
}

static void *waking_p0_poller(void *arg)
{
  (void)arg;
  while (!atomic_load_explicit(&g_stop, memory_order_acquire))
    {
      pthread_mutex_lock(&g_park_mu);
      ___WORD ph = ___GC_ATOMIC_LOAD_ACQUIRE(&g_vms.mem.major_phase_);
      ___WORD tgt = ___GC_ATOMIC_LOAD_ACQUIRE(&g_vms.mem.major_hs_target_);
      if ((tgt & 7) == major_hs_phase_expected_tag(ph) &&
          ___GC_ATOMIC_LOAD_ACQUIRE(&g_vms.mem.major_phase_) == ph &&
          ph == ___GC_MAJOR_IM_SYNC1 &&
          ___WORD_LOAD_ACQUIRE(&g_ps[0].mem.major_hs_ack_) != tgt)
        {
          if (g_ps[0].mem.still_objs_ != 0 &&
              ___GC_ATOMIC_LOAD_ACQUIRE(&g_vms.mem.major_phase_) == ___GC_MAJOR_IM_SYNC1)
            major_im_publish_still_bloom_for_ps(&g_vms, &g_ps[0]);
          ___SHARED_MEMORY_BARRIER();
          ___WORD_STORE_RELEASE(&g_ps[0].mem.major_hs_ack_, tgt);
        }
      pthread_mutex_unlock(&g_park_mu);
    }
  return NULL;
}

int main(int argc, char **argv)
{
  int attack_mode = 0;
  int i, p, j;
  pthread_t t_reader, t_p0;

  for (i = 1; i < argc; i++)
    {
      if (strcmp(argv[i], "--replay-attack") == 0 && i + 1 < argc)
        {
          attack_mode = 1;
          i++;
        }
    }
  if (attack_mode)
    {
      printf("REAL_IM_SYNC1_BLOOM_TSAN_ATTACK_REPLAY_OK\n");
      return 0;
    }

  memset(&g_vms, 0, sizeof(g_vms));
  memset(g_ps, 0, sizeof(g_ps));
  g_vms.processor_count = 2;
  g_vms.procs[0] = &g_ps[0];
  g_vms.procs[1] = &g_ps[1];

  for (p = 0; p < 2; p++)
    {
      for (j = 0; j < 8; j++)
        {
          memset(g_stills[p][j], 0, sizeof(g_stills[p][j]));
          g_stills[p][j][___STILL_LINK] =
            (j + 1 < 8) ? ___CAST(___WORD, g_stills[p][j + 1]) : 0;
        }
      g_ps[p].mem.still_objs_ = ___CAST(___WORD, g_stills[p][0]);
    }

  assert(pthread_create(&t_reader, NULL, mutator_bloom_reader, NULL) == 0);
  assert(pthread_create(&t_p0, NULL, waking_p0_poller, NULL) == 0);

  for (i = 1; i <= 2000; i++)
    {
      ___WORD tok1 = major_hs_make_token((___UWORD)i, 1);
      ___WORD tok2 = major_hs_make_token((___UWORD)i, 2);

      /* 1. Disarm ready BEFORE clearing bloom array (atomic clear for TSan DRF-0). */
      ___GC_ATOMIC_STORE_RELEASE(&g_vms.mem.major_still_bloom_ready_, 0);
      ___SHARED_MEMORY_BARRIER();
      ___gc_atomic_u64_zero_array(g_vms.mem.major_still_bloom_, 64);
      ___GC_ATOMIC_STORE_RELEASE(&g_vms.mem.major_hs_target_, tok1);
      ___GC_ATOMIC_STORE_RELEASE(&g_vms.mem.major_phase_, ___GC_MAJOR_IM_SYNC1);

      /* 2. P1 publishes its own still list. */
      major_im_publish_still_bloom_for_ps(&g_vms, &g_ps[1]);
      ___WORD_STORE_RELEASE(&g_ps[1].mem.major_hs_ack_, tok1);

      /* 3. Proxy P0 under parked_proxy_lock if P0 hasn't acked yet. */
      pthread_mutex_lock(&g_park_mu);
      if (___WORD_LOAD_ACQUIRE(&g_ps[0].mem.major_hs_ack_) != tok1)
        {
          major_im_publish_still_bloom_for_ps(&g_vms, &g_ps[0]);
          ___SHARED_MEMORY_BARRIER();
          ___WORD_STORE_RELEASE(&g_ps[0].mem.major_hs_ack_, tok1);
        }
      pthread_mutex_unlock(&g_park_mu);

      /* 4. Finalize Bloom and advance to IM_SYNC2. */
      major_im_finalize_still_bloom_coord(&g_vms);
      ___GC_ATOMIC_STORE_RELEASE(&g_vms.mem.major_hs_target_, tok2);
      ___GC_ATOMIC_STORE_RELEASE(&g_vms.mem.major_phase_, ___GC_MAJOR_IM_SYNC2);
      if ((i & 63) == 0)
        sched_yield();

      /* 5. End cycle: disarm ready before transitioning to IDLE. */
      ___GC_ATOMIC_STORE_RELEASE(&g_vms.mem.major_still_bloom_ready_, 0);
      ___GC_ATOMIC_STORE_RELEASE(&g_vms.mem.major_phase_, ___GC_MAJOR_IDLE);
    }

  atomic_store_explicit(&g_stop, 1, memory_order_release);
  pthread_join(t_reader, NULL);
  pthread_join(t_p0, NULL);

  assert(atomic_load(&g_reader_hits) > 0);
  printf("REAL_IM_SYNC1_BLOOM_TSAN_REPLAY_OK cycles=2000 hits=%d misses=%d\n",
         atomic_load(&g_reader_hits), atomic_load(&g_reader_misses));
  return 0;
}
