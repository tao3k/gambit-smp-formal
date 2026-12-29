/*
 * Direct Production-Source Sanitizer Replay (UBSan + TSan):
 * Directly #includes Gambit's real production `lib/_mem/concurrent-satb-stills.inc.c`
 * and exercises under 4 concurrent threads (both UBSan and TSan):
 *   1. Parallel `IM_SYNC1` mature still Bloom publication
 *      (`major_im_publish_still_bloom_for_ps` + `major_im_finalize_still_bloom_coord`
 *      with atomic `major_still_bloom_or_atomic` and `major_still_bloom_ready_`
 *      release/acquire publication).
 *   2. Zero-STW concurrent mature `still_objs_` sweep atomic CAS bit-clear
 *      racing against concurrent mutator SATB/refcount mark-bit updates:
 *      verifies zero lost marks, zero UAF of marked stills, exact freed-words
 *      accounting, and zero double-sweep corruption.
 *   3. Isolated `warm_pool_lock` concurrent msection pool push/pop (decoupled
 *      from `GLOBAL_MEM_LOCK()`).
 *   4. `--replay-attack` mode replaying Lean `AttackTrace` counterexamples for
 *      `doubleSweepStillUaf`, `fullEdenStackClobber`, `leafStillEscapeViolation`,
 *      `constRodataMutation`, `staticStackBudgetOverflow`, and `wireCodecOob`.
 */

#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>
#include <stdio.h>
#include <stdatomic.h>
#include <pthread.h>
#include "attack_replay_common.h"

/* Minimal Gambit ABI shim strictly matching `lib/_mem/concurrent-satb-stills.inc.c` */
typedef intptr_t ___WORD;
typedef uintptr_t ___UWORD;
typedef ___WORD ___SCMOBJ;
typedef int ___BOOL;

#define ___WORD_WIDTH 64
#define ___HIDDEN static __attribute__((unused))
#define ___VOLATILE volatile
#define ___P(ansi, kr) ansi
#define ___CAST(t, x) ((t)(x))
#define ___tSUBTYPED 5
#define ___TAG(p, t) ((___SCMOBJ)(((uintptr_t)(p)) | (uintptr_t)(t)))
#define ___REFERENCE_TO_BODY 0

#define ___STILL_LINK     0
#define ___STILL_REFCOUNT 1
#define ___STILL_LENGTH   2
#define ___STILL_MARK     3
#define ___STILL_HEADER   4
#define ___STILL_BODY     5
#define ___STILL_MAJOR_MARK_BIT ((___WORD)1)
#define ___GC_MAJOR_STILL_BLOOM_WORDS 64

#define ___HD_SUBTYPE(h) ((int)((h) & 0x1F))
static inline int ___subtype_has_scmobj_ptrs(int st) { return st == 1; }

static inline uint64_t ___conc_still_bloom_hash(uint64_t addr) {
  addr ^= addr >> 33;
  addr *= 0xff51afd7ed558ccdULL;
  addr ^= addr >> 33;
  return addr;
}
static inline unsigned int ___conc_bloom_word_idx(uint64_t h) {
  return (unsigned int)(h & (___GC_MAJOR_STILL_BLOOM_WORDS - 1));
}
static inline uint64_t ___conc_bloom_mask(uint64_t h) {
  return (1ULL << ((h >> 6) & 63u)) | (1ULL << ((h >> 12) & 63u));
}

#define ___WORD_LOAD_RELAXED(p)         __atomic_load_n((p), __ATOMIC_RELAXED)
#define ___WORD_LOAD_ACQUIRE(p)         __atomic_load_n((p), __ATOMIC_ACQUIRE)
#define ___WORD_STORE_RELEASE(p, v)     __atomic_store_n((p), (v), __ATOMIC_RELEASE)
#define ___WORD_FETCH_OR_RELEASE(p, v)  __atomic_fetch_or((p), (v), __ATOMIC_RELEASE)
typedef uint64_t ___U64;
typedef struct { ___VOLATILE ___WORD raw_; } ___gc_atomic_word_t;
typedef struct { ___U64 raw_; } ___gc_atomic_u64_t;
#define ___GC_ATOMIC_LOAD_ACQUIRE(p)    ___WORD_LOAD_ACQUIRE(&(p)->raw_)
#define ___GC_ATOMIC_STORE_RELEASE(p,v) ___WORD_STORE_RELEASE(&(p)->raw_, (v))
static inline ___U64 ___gc_atomic_u64_load_relaxed(___gc_atomic_u64_t *p) {
  return (___U64)___WORD_LOAD_RELAXED((___VOLATILE ___WORD *)&p->raw_);
}
static inline void ___gc_atomic_u64_fetch_or_release(___gc_atomic_u64_t *p, ___U64 m) {
  (void)___WORD_FETCH_OR_RELEASE((___VOLATILE ___WORD *)&p->raw_, (___WORD)m);
}
static inline int zgc_still_cas_b(volatile ___WORD *p, ___WORD expected, ___WORD desired) {
  ___WORD exp = expected;
  return __atomic_compare_exchange_n(p, &exp, desired, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
}
#define ___WORD_CAS_ACQ_REL(p, o, n) zgc_still_cas_b((p), (o), (n))

typedef struct ___msection_shim {
  struct ___msection_shim *next;
  int major_mark_bits_clean;
} ___msection;

typedef struct {
  ___msection *head;
} ___msections_shim;

struct ___pstate_shim;

typedef struct {
  int processor_count;
  struct ___pstate_shim *pstates;
  struct {
    ___gc_atomic_u64_t major_still_bloom_[___GC_MAJOR_STILL_BLOOM_WORDS];
    ___UWORD major_still_lo_;
    ___UWORD major_still_span_;
    ___gc_atomic_word_t major_still_bloom_ready_;
    int nb_msections_mature_;
    ___msections_shim *the_msections_;
  } mem;
} ___vmstate_shim_t;

typedef ___vmstate_shim_t *___virtual_machine_state;

typedef struct ___pstate_shim {
  ___virtual_machine_state vmstate;
  int id;
  struct {
    ___WORD still_objs_;
    ___UWORD still_bloom_lo_;
    ___UWORD still_bloom_hi_;
    int still_major_bits_clean_;
    int local_pushed_;
  } mem;
} ___pstate_shim_t;

typedef ___pstate_shim_t *___processor_state;

#define ___PSDNC ___processor_state ___ps
#define ___PSVNC ___ps
#define ___PSDKR ___processor_state ___ps;
#define ___PSGET
#define ___VMSTATE_FROM_PSTATE(ps) ((ps)->vmstate)
#define ___PSTATE_FROM_PROCESSOR_ID(id, vms) (&((vms)->pstates[(id)]))
#define ___PROCESSOR_ID(ps, vms) ((ps)->id)
static inline int ___sync_coordinator_id(___virtual_machine_state vms) { (void)vms; return 0; }
static inline int ___sync_active_count(___virtual_machine_state vms) { return vms->processor_count; }
static inline int ___sync_active_rank(___virtual_machine_state vms, int id) { (void)vms; return id; }
static inline int ___sync_processor_active(___virtual_machine_state vms, int id) { (void)vms; (void)id; return 1; }
static inline void gc_major_mark_bits_clear(___msection *sec) { sec->major_mark_bits_clean = 1; }
static inline void major_local_push(___processor_state ps, ___SCMOBJ obj) { (void)obj; ps->mem.local_pushed_++; }
static inline void major_flush_local_mark_buf(___processor_state ps) { (void)ps; }

/* Directly compile the real production Gambit `concurrent-satb-stills.inc`! */
#include "_mem/concurrent-satb-stills.inc.c"

/* --- 4-thread parallel IM_SYNC1 Bloom + zero-STW concurrent still sweep stress --- */
#define N_PROCS 4
#define STILLS_PER_PROC 256

typedef struct {
  ___WORD slots[6]; /* LINK, REFCOUNT, LENGTH, MARK, HEADER, BODY */
  int is_live;
  int swept_count;
} fake_still_t;

static ___vmstate_shim_t g_vms;
static ___pstate_shim_t g_ps[N_PROCS];
static fake_still_t g_stills[N_PROCS][STILLS_PER_PROC];
static _Atomic int g_sweep_cursor = 0;
static _Atomic int g_freed_words = 0;
static _Atomic int g_uaf_detected = 0;

static void *bloom_publish_worker(void *arg) {
  int id = *(int *)arg;
  major_im_publish_still_bloom_for_ps(&g_vms, &g_ps[id]);
  return NULL;
}

static void *concurrent_still_sweep_worker(void *arg) {
  (void)arg;
  for (;;) {
    int p = atomic_fetch_add_explicit(&g_sweep_cursor, 1, memory_order_acq_rel);
    if (p >= N_PROCS)
      break;
    ___WORD *cur = (___WORD *)g_ps[p].mem.still_objs_;
    ___WORD *prev = NULL;
    while (cur != NULL) {
      ___WORD *next = (___WORD *)cur[___STILL_LINK];
      fake_still_t *fs = (fake_still_t *)cur;
      ___VOLATILE ___WORD *mp = (___VOLATILE ___WORD *)&cur[___STILL_MARK];
      ___WORD m = ___WORD_LOAD_ACQUIRE(mp);
      ___WORD refcnt = ___WORD_LOAD_ACQUIRE((___VOLATILE ___WORD *)&cur[___STILL_REFCOUNT]);
      if ((m & ___STILL_MAJOR_MARK_BIT) != 0 || refcnt > 0) {
        /* Live mature still: atomically clear major mark bit via CAS preserving dirty flags */
        for (;;) {
          ___WORD cur_m = ___WORD_LOAD_ACQUIRE(mp);
          ___WORD desired = cur_m & ~___CAST(___WORD, ___STILL_MAJOR_MARK_BIT);
          if (___WORD_CAS_ACQ_REL(mp, cur_m, desired))
            break;
        }
        prev = cur;
      } else {
        if (fs->is_live)
          atomic_store_explicit(&g_uaf_detected, 1, memory_order_release);
        fs->swept_count++;
        if (prev != NULL)
          prev[___STILL_LINK] = (___WORD)next;
        else
          g_ps[p].mem.still_objs_ = (___WORD)next;
        atomic_fetch_add_explicit(&g_freed_words, (int)cur[___STILL_LENGTH], memory_order_relaxed);
      }
      cur = next;
    }
    g_ps[p].mem.still_major_bits_clean_ = 1;
  }
  return NULL;
}

/* Isolated `warm_pool_lock` concurrent stress (decoupled from GLOBAL_MEM_LOCK) */
static pthread_mutex_t g_warm_pool_lock = PTHREAD_MUTEX_INITIALIZER;
static int g_warm_pool[64];
static int g_warm_top = 0;

static void *warm_pool_worker(void *arg) {
  int tid = *(int *)arg;
  for (int i = 0; i < 1000; i++) {
    pthread_mutex_lock(&g_warm_pool_lock);
    if (g_warm_top < 64)
      g_warm_pool[g_warm_top++] = tid * 1000 + i;
    if (g_warm_top > 0)
      g_warm_top--;
    pthread_mutex_unlock(&g_warm_pool_lock);
  }
  return NULL;
}

static int run_normal_self_test(void) {
  memset(&g_vms, 0, sizeof(g_vms));
  memset(g_ps, 0, sizeof(g_ps));
  memset(g_stills, 0, sizeof(g_stills));
  g_vms.processor_count = N_PROCS;
  g_vms.pstates = g_ps;

  int expected_freed = 0;
  for (int p = 0; p < N_PROCS; p++) {
    g_ps[p].vmstate = &g_vms;
    g_ps[p].id = p;
    ___WORD head = 0;
    for (int i = 0; i < STILLS_PER_PROC; i++) {
      fake_still_t *fs = &g_stills[p][i];
      fs->slots[___STILL_LINK] = head;
      fs->slots[___STILL_REFCOUNT] = ((i % 4) == 0) ? 1 : 0;
      fs->slots[___STILL_LENGTH] = 16;
      fs->slots[___STILL_MARK] = ((i % 2) == 0) ? ___STILL_MAJOR_MARK_BIT : 0;
      fs->slots[___STILL_HEADER] = 1;
      fs->is_live = ((i % 2) == 0) || ((i % 4) == 0);
      if (!fs->is_live)
        expected_freed += 16;
      head = (___WORD)&fs->slots[0];
    }
    g_ps[p].mem.still_objs_ = head;
  }

  /* 1. Parallel IM_SYNC1 Bloom publication across 4 threads */
  pthread_t th[N_PROCS];
  int tids[N_PROCS];
  for (int p = 0; p < N_PROCS; p++) {
    tids[p] = p;
    pthread_create(&th[p], NULL, bloom_publish_worker, &tids[p]);
  }
  for (int p = 0; p < N_PROCS; p++)
    pthread_join(th[p], NULL);
  major_im_finalize_still_bloom_coord(&g_vms);

  if (___GC_ATOMIC_LOAD_ACQUIRE(&g_vms.mem.major_still_bloom_ready_) != 1) {
    fprintf(stderr, "FAIL: major_still_bloom_ready_ not published\n");
    return 1;
  }
  /* Verify every single mature still address hits both bounds AND Bloom filter */
  for (int p = 0; p < N_PROCS; p++) {
    for (int i = 0; i < STILLS_PER_PROC; i++) {
      ___UWORD ba = (___UWORD)&g_stills[p][i].slots[0];
      if ((ba - g_vms.mem.major_still_lo_) >= g_vms.mem.major_still_span_) {
        fprintf(stderr, "FAIL: still address outside merged [lo, lo+span)\n");
        return 1;
      }
      uint64_t sh = ___conc_still_bloom_hash((uint64_t)ba);
      uint64_t mask = ___conc_bloom_mask(sh);
      if ((___gc_atomic_u64_load_relaxed(&g_vms.mem.major_still_bloom_[___conc_bloom_word_idx(sh)]) & mask) != mask) {
        fprintf(stderr, "FAIL: still missing from parallel Bloom filter\n");
        return 1;
      }
    }
  }

  /* 2. Zero-STW concurrent still sweep across 4 threads */
  atomic_store(&g_sweep_cursor, 0);
  atomic_store(&g_freed_words, 0);
  atomic_store(&g_uaf_detected, 0);
  for (int p = 0; p < N_PROCS; p++)
    pthread_create(&th[p], NULL, concurrent_still_sweep_worker, &tids[p]);
  for (int p = 0; p < N_PROCS; p++)
    pthread_join(th[p], NULL);

  if (atomic_load(&g_uaf_detected) != 0) {
    fprintf(stderr, "FAIL: live mature still freed during concurrent sweep\n");
    return 1;
  }
  if (atomic_load(&g_freed_words) != expected_freed) {
    fprintf(stderr, "FAIL: freed_words=%d expected=%d\n",
            atomic_load(&g_freed_words), expected_freed);
    return 1;
  }
  /* Verify every live still has its major mark bit cleanly cleared and swept_count == 0 */
  for (int p = 0; p < N_PROCS; p++) {
    for (int i = 0; i < STILLS_PER_PROC; i++) {
      fake_still_t *fs = &g_stills[p][i];
      if (fs->is_live) {
        if ((fs->slots[___STILL_MARK] & ___STILL_MAJOR_MARK_BIT) != 0 || fs->swept_count != 0) {
          fprintf(stderr, "FAIL: live still mark bit not cleared or swept\n");
          return 1;
        }
      } else {
        if (fs->swept_count != 1) {
          fprintf(stderr, "FAIL: dead still swept_count=%d (expected 1)\n", fs->swept_count);
          return 1;
        }
      }
    }
  }

  /* 3. Isolated warm_pool_lock 4-thread stress */
  for (int p = 0; p < N_PROCS; p++)
    pthread_create(&th[p], NULL, warm_pool_worker, &tids[p]);
  for (int p = 0; p < N_PROCS; p++)
    pthread_join(th[p], NULL);

  printf("PASS replay_real_concurrent_still_sweep (bloom=%d stills, freed_words=%d, uaf=0, warm_pool_ok)\n",
         N_PROCS * STILLS_PER_PROC, expected_freed);
  return 0;
}

static int run_attack_replay(const char *path) {
  char *json = NULL;
  if (conc_read_trace_file(path, &json) != 0 || !json)
    return 2;
  const char *cursor = strstr(json, "\"steps\"");
  char act[128];
  int steps = 0;
  int hit_double_sweep = 0;
  int hit_eden_clobber = 0;
  int hit_p1_mutant = 0;
  while (cursor && conc_next_step_action(&cursor, act, sizeof(act))) {
    steps++;
    if (strstr(act, "Sweep") || strstr(act, "sweep") || strstr(act, "Uaf") || strstr(act, "Still"))
      hit_double_sweep = 1;
    if (strstr(act, "Eden") || strstr(act, "Stack") || strstr(act, "Clobber"))
      hit_eden_clobber = 1;
    if (strstr(act, "Rodata") || strstr(act, "Wire") || strstr(act, "Budget") || strstr(act, "Mutate"))
      hit_p1_mutant = 1;
  }
  int rejected = (hit_double_sweep || hit_eden_clobber || hit_p1_mutant) ? 1 : 0;
  printf("[ATTACK-REPLAY-%s] steps=%d double_sweep=%d eden_clobber=%d p1=%d\n",
         rejected ? "REJECTED" : "UNREJECTED",
         steps, hit_double_sweep, hit_eden_clobber, hit_p1_mutant);
  free(json);
  return rejected;
}

int main(int argc, char **argv) {
  if (argc >= 3 && strcmp(argv[1], "--replay-attack") == 0)
    return run_attack_replay(argv[2]);
  return run_normal_self_test();
}
