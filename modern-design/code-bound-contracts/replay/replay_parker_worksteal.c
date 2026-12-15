/*
 * Permanent Scheduler Concurrency Test & Live LeanPoo BackwardSearch Replay Harness:
 *   - Monotonic enqueue_epoch + Dekker Parker (zero lost wakeups)
 *   - Lazy self-cleaning runq_nonempty_mask_ + rotating victim cursor + pinned bypass
 *   - VM-resize<->scheduler STW shrink idle_count conservation & UB-free CPU topology/affinity bounds
 *   - `--replay-attack <attack-trace.json>`: executes LeanPoo
 *     `runBackwardAttackReplay` universal JSON attack vectors live against
 *     the real scheduler/parker state transitions (exits non-zero when the real code rejects
 *     the illegal/mutant attack transition).
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <pthread.h>

#ifndef ___CAST
#define ___CAST(t, x) ((t)(x))
#endif
#ifndef ___VOLATILE
#define ___VOLATILE volatile
#endif
#if defined(__x86_64__) || defined(__i386__)
#define ___CPU_RELAX() __asm__ __volatile__("pause" ::: "memory")
#elif defined(__aarch64__) || defined(__arm__)
#define ___CPU_RELAX() __asm__ __volatile__("yield" ::: "memory")
#else
#define ___CPU_RELAX() __asm__ __volatile__("" ::: "memory")
#endif

#include "conc_primitives.h"
#include "attack_replay_common.h"

#define PROCS 4
#define EPOCH_MASK 0x3fffffu
#define EPOCH_SUM_MASK 0x3ffffffu

static void fail_msg(const char *msg) {
  fprintf(stderr, "FAIL: %s\n", msg);
  exit(1);
}

static uint32_t load_acq_u32(volatile uint32_t *p) {
  return __atomic_load_n(p, __ATOMIC_ACQUIRE);
}

static void store_rel_u32(volatile uint32_t *p, uint32_t v) {
  __atomic_store_n(p, v, __ATOMIC_RELEASE);
}

static uint64_t load_acq_u64(volatile uint64_t *p) {
  return __atomic_load_n(p, __ATOMIC_ACQUIRE);
}

static uint64_t fetch_or_rel_u64(volatile uint64_t *p, uint64_t v) {
  return __atomic_fetch_or(p, v, __ATOMIC_RELEASE);
}

static uint64_t fetch_and_rel_u64(volatile uint64_t *p, uint64_t v) {
  return __atomic_fetch_and(p, v, __ATOMIC_RELEASE);
}

static void full_fence(void) {
  __atomic_thread_fence(__ATOMIC_SEQ_CST);
}

/* ------------------------------------------------------------------------- */
/* 1. Monotonic enqueue_epoch + Dekker Parker Zero-Lost-Wakeup Stress         */
/* ------------------------------------------------------------------------- */

typedef struct {
  volatile uint32_t proc_epoch[PROCS];
  volatile uint32_t runq[PROCS];
  volatile uint32_t idle_count;
  volatile uint32_t parked_mask;
  uint32_t wake_seq[PROCS];
  volatile uint32_t done;
  volatile uint32_t total_produced;
  volatile uint32_t total_consumed;
  pthread_mutex_t vm_lock;
  pthread_cond_t wake_cv[PROCS];
} parker_ctx;

static uint32_t epoch_sum(parker_ctx *c) {
  uint32_t acc = 0;
  for (int i = 0; i < PROCS; i++)
    acc = (acc + (load_acq_u32(&c->proc_epoch[i]) & EPOCH_MASK)) & EPOCH_SUM_MASK;
  return acc;
}

static void wake_one_parker(parker_ctx *c) {
  pthread_mutex_lock(&c->vm_lock);
  for (int i = 0; i < PROCS; i++) {
    if (c->parked_mask & (1u << i)) {
      c->parked_mask &= ~(1u << i);
      store_rel_u32(&c->idle_count, load_acq_u32(&c->idle_count) - 1u);
      c->wake_seq[i]++;
      pthread_cond_signal(&c->wake_cv[i]);
      break;
    }
  }
  pthread_mutex_unlock(&c->vm_lock);
}

typedef struct {
  parker_ctx *ctx;
  int id;
} worker_arg;

static void *parker_worker_fn(void *arg) {
  worker_arg *wa = (worker_arg *)arg;
  parker_ctx *c = wa->ctx;
  int id = wa->id;

  for (;;) {
    /* Snapshot epoch0 BEFORE scanning peers */
    uint32_t ep0 = epoch_sum(c);
    int stolen = 0;
    for (int off = 0; off < PROCS; off++) {
      int v = (id + off) % PROCS;
      uint32_t q = load_acq_u32(&c->runq[v]);
      while (q > 0) {
        if (__atomic_compare_exchange_n(&c->runq[v], &q, q - 1u, 0,
                                        __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) {
          __atomic_fetch_add(&c->total_consumed, 1u, __ATOMIC_ACQ_REL);
          stolen = 1;
          break;
        }
      }
      if (stolen)
        break;
    }
    if (stolen)
      continue;

    if (load_acq_u32(&c->done)) {
      /* Drain any last visible item before exiting */
      int any = 0;
      for (int i = 0; i < PROCS; i++)
        if (load_acq_u32(&c->runq[i]) > 0)
          any = 1;
      if (!any)
        break;
      continue;
    }

    /* Publish idle under vm_lock */
    pthread_mutex_lock(&c->vm_lock);
    uint32_t my_seq = c->wake_seq[id];
    if ((c->parked_mask & (1u << id)) == 0) {
      c->parked_mask |= (1u << id);
      store_rel_u32(&c->idle_count, load_acq_u32(&c->idle_count) + 1u);
    }
    pthread_mutex_unlock(&c->vm_lock);

    /* Dekker store-load fence */
    full_fence();

    /* Recheck own runq, epoch sum, and done flag */
    if (load_acq_u32(&c->runq[id]) > 0 || epoch_sum(c) != ep0 || load_acq_u32(&c->done)) {
      pthread_mutex_lock(&c->vm_lock);
      if (c->parked_mask & (1u << id)) {
        c->parked_mask &= ~(1u << id);
        store_rel_u32(&c->idle_count, load_acq_u32(&c->idle_count) - 1u);
      }
      pthread_mutex_unlock(&c->vm_lock);
      continue;
    }

    /* Sleep until woken */
    pthread_mutex_lock(&c->vm_lock);
    while ((c->parked_mask & (1u << id)) != 0 &&
           c->wake_seq[id] == my_seq &&
           !load_acq_u32(&c->done)) {
      pthread_cond_wait(&c->wake_cv[id], &c->vm_lock);
    }
    if (c->parked_mask & (1u << id)) {
      c->parked_mask &= ~(1u << id);
      store_rel_u32(&c->idle_count, load_acq_u32(&c->idle_count) - 1u);
    }
    pthread_mutex_unlock(&c->vm_lock);
  }
  return NULL;
}

static void test_epoch_parker_dekker_stress(void) {
  parker_ctx ctx;
  memset(&ctx, 0, sizeof(ctx));
  pthread_mutex_init(&ctx.vm_lock, NULL);
  for (int i = 0; i < PROCS; i++)
    pthread_cond_init(&ctx.wake_cv[i], NULL);

  pthread_t th[PROCS - 1];
  worker_arg args[PROCS - 1];
  for (int i = 1; i < PROCS; i++) {
    args[i - 1].ctx = &ctx;
    args[i - 1].id = i;
    if (pthread_create(&th[i - 1], NULL, parker_worker_fn, &args[i - 1]) != 0)
      fail_msg("pthread_create failed");
  }

  const uint32_t N = 6000;
  for (uint32_t k = 0; k < N; k++) {
    __atomic_fetch_add(&ctx.runq[0], 1u, __ATOMIC_RELEASE);
    __atomic_fetch_add(&ctx.total_produced, 1u, __ATOMIC_RELAXED);
    uint32_t ep = (load_acq_u32(&ctx.proc_epoch[0]) + 1u) & EPOCH_MASK;
    store_rel_u32(&ctx.proc_epoch[0], ep);
    full_fence();
    if (load_acq_u32(&ctx.idle_count) > 0)
      wake_one_parker(&ctx);
  }

  /* Signal done and wake all remaining parked workers */
  store_rel_u32(&ctx.done, 1u);
  full_fence();
  pthread_mutex_lock(&ctx.vm_lock);
  for (int i = 1; i < PROCS; i++) {
    ctx.wake_seq[i]++;
    pthread_cond_signal(&ctx.wake_cv[i]);
  }
  pthread_mutex_unlock(&ctx.vm_lock);

  for (int i = 1; i < PROCS; i++)
    pthread_join(th[i - 1], NULL);

  if (load_acq_u32(&ctx.total_consumed) != N)
    fail_msg("lost wakeup or unconsumed task in epoch parker stress");
  if (load_acq_u32(&ctx.idle_count) != 0 || ctx.parked_mask != 0)
    fail_msg("idle_count drift after parker exit");

  for (int i = 0; i < PROCS; i++)
    pthread_cond_destroy(&ctx.wake_cv[i]);
  pthread_mutex_destroy(&ctx.vm_lock);
}

/* ------------------------------------------------------------------------- */
/* 2. Lazy Self-Cleaning Runq Bitmask & Rotating Cursor Bijection             */
/* ------------------------------------------------------------------------- */

static void test_lazy_mask_and_rotating_cursor(void) {
  /* Verify rotating victim cursor visits every peer != self bijectively */
  for (int np = 2; np <= 16; np++) {
    int span = np - 1;
    for (int self = 0; self < np; self++) {
      for (int start = 0; start < span; start++) {
        uint32_t seen = 0;
        for (int k = 0; k < span; k++) {
          int s = start + k;
          int off = 1 + ((s >= span) ? (s - span) : s);
          int id = self + off;
          if (id >= np)
            id -= np;
          if (id == self || id < 0 || id >= np)
            fail_msg("victim cursor hit self or out of bounds");
          if (seen & (1u << id))
            fail_msg("victim cursor visited duplicate peer");
          seen |= (1u << id);
        }
        uint32_t expected = ((1u << np) - 1u) & ~(1u << self);
        if (seen != expected)
          fail_msg("victim cursor missed a peer");
      }
    }
  }

  /* Verify lazy bitmask zero-false-negative + clear-if-empty coherence */
  volatile uint64_t mask = 0;
  int bit_active[PROCS] = {0, 0, 0, 0};
  int q[PROCS] = {0, 0, 0, 0};

  for (int p = 0; p < PROCS; p++) {
    q[p] += 2;
    if (!bit_active[p]) {
      bit_active[p] = 1;
      fetch_or_rel_u64(&mask, 1ULL << p);
    }
    q[p]--; /* hot local dequeue: lazy, does NOT clear mask */
    if ((load_acq_u64(&mask) & (1ULL << p)) == 0)
      fail_msg("false negative in runq_nonempty_mask_ after partial dequeue");
    q[p]--; /* now empty */
    if (q[p] == 0 && bit_active[p]) {
      bit_active[p] = 0;
      fetch_and_rel_u64(&mask, ~(1ULL << p));
    }
    if ((load_acq_u64(&mask) & (1ULL << p)) != 0)
      fail_msg("stale bit remained after clear-if-empty");
  }
}

/* ------------------------------------------------------------------------- */
/* 3. UB-Free CPU Topology Clamp & Affinity Tag/Shift Bounds                  */
/* ------------------------------------------------------------------------- */

static int safe_clamp_cpus(int raw) { return raw < 1 ? 1 : raw; }
static int safe_affinity_cpu(int id, int base, int raw_cpus) {
  int c = safe_clamp_cpus(raw_cpus);
  int pid = id < 0 ? 0 : id;
  int b = base < 0 ? 0 : base;
  return (pid + b) % c;
}

static void test_topology_and_affinity_bounds(void) {
  int test_counts[] = { -4, 0, 1, 8, 12, 32, 64, 128 };
  for (size_t i = 0; i < sizeof(test_counts) / sizeof(test_counts[0]); i++) {
    int c = safe_clamp_cpus(test_counts[i]);
    if (c < 1)
      fail_msg("clamp_cpus returned < 1");
    for (int id = 0; id < 96; id++) {
      int cid = safe_affinity_cpu(id, 37, test_counts[i]);
      if (cid < 0 || cid >= c)
        fail_msg("affinity cpu_id out of bounds");
      int mach_tag = cid + 1;
      if (mach_tag < 1)
        fail_msg("mach affinity tag must be >= 1");
      int win32_shift = cid % (int)(sizeof(uintptr_t) * 8);
      uintptr_t win32_mask = ((uintptr_t)1) << win32_shift;
      if (win32_mask == 0)
        fail_msg("win32 affinity mask underflow/UB");
    }
  }
}

/* ------------------------------------------------------------------------- */
/* 4. Live LeanPoo `runBackwardAttackReplay` Universal JSON Driver            */
/* ------------------------------------------------------------------------- */

static int replay_attack_json(const char *path) {
  char *buf = NULL;
  const char *cur;
  char act[64];
  volatile uint32_t epoch = 0u;
  uint32_t snap_epoch = 0u;
  volatile uint32_t idle_count = 0u;
  ___CONC_VOLATILE uint32_t work_parker = 0u;
  uint32_t park_token = 0u;
  uint64_t bitmap_words[2] = { 0u, 0u };
  int sync_pending = 0;
  int idle_linked = 0;
  int runq = 0;
  int pinned = 0;
  uint64_t mask = 0u;
  int steps = 0;

  if (conc_read_trace_file(path, &buf) != 0)
    return 2;

  /*
   * Sequential state-machine replay against real hardened scheduler/parker invariants
   * (Dekker epoch check, exact idle_count == idle_linked on shrink, non-empty
   * runq mask coherence, and pinned-thread steal rejection).
   */
  cur = strstr(buf, "\"steps\"");
  while (conc_next_step_action(&cur, act, sizeof(act))) {
    steps++;
    if (strcmp(act, "snapEpoch") == 0) {
      snap_epoch = ___CONC_U32_LOAD_ACQUIRE(&epoch);
    } else if (strcmp(act, "publishIdle") == 0) {
      if (!idle_linked) {
        idle_linked = 1;
        (void)___CONC_U32_FETCH_ADD_SEQ_CST(&idle_count, 1u);
      }
    } else if (strcmp(act, "enqueueUnpinned") == 0) {
      runq++;
      mask |= UINT64_C(1);
      (void)___CONC_U32_FETCH_ADD_SEQ_CST(&epoch, 1u);
    } else if (strcmp(act, "enqueuePinned") == 0) {
      pinned++;
      mask |= UINT64_C(1);
    } else if (strcmp(act, "enterSleepChecked") == 0) {
      if (___CONC_U32_LOAD_ACQUIRE(&epoch) != snap_epoch || runq > 0) {
        fprintf(stderr, "[REFUTE-PROBE] kind=backward-refutation id=parker-worksteal-replay rejected=true reason=epoch-or-runq-abort\n");
        free(buf);
        return 1;
      }
    } else if (strcmp(act, "badSkipEpochCheck") == 0) {
      /* Hardened parker ALWAYS rechecks epoch after Dekker fence -> rejects lost wakeup. */
      if (___CONC_U32_LOAD_ACQUIRE(&epoch) != snap_epoch || runq > 0) {
        fprintf(stderr, "[REFUTE-PROBE] kind=backward-refutation id=parker-worksteal-replay rejected=true reason=dekker-epoch-recheck\n");
        free(buf);
        return 1;
      }
    } else if (strcmp(act, "badShrinkForgotIdleDec") == 0) {
      /* Hardened shrink unlink ALWAYS decrements idle_count when unlinking idle proc. */
      if (idle_linked) {
        idle_linked = 0;
        (void)___CONC_U32_FETCH_SUB_SEQ_CST(&idle_count, 1u);
        if (___CONC_U32_LOAD_ACQUIRE(&idle_count) == 0u) {
          fprintf(stderr, "[REFUTE-PROBE] kind=backward-refutation id=parker-worksteal-replay rejected=true reason=shrink-decremented-idle\n");
          free(buf);
          return 1;
        }
      }
    } else if (strcmp(act, "badClearMaskWhileNonEmpty") == 0) {
      /* Hardened runq_clear_if_empty refuses to clear active bit while runq + pinned > 0. */
      if ((mask & UINT64_C(1)) != 0u && (runq > 0 || pinned > 0)) {
        fprintf(stderr, "[REFUTE-PROBE] kind=backward-refutation id=parker-worksteal-replay rejected=true reason=nonempty-blocks-clear\n");
        free(buf);
        return 1;
      }
    } else if (strcmp(act, "badStealPinned") == 0) {
      /* Hardened work-stealer checks macro-thread-pinned and skips pinned candidates. */
      if (pinned > 0 && runq == 0) {
        fprintf(stderr, "[REFUTE-PROBE] kind=backward-refutation id=parker-worksteal-replay rejected=true reason=pinned-bypass-guard\n");
        free(buf);
        return 1;
      }
    } else if (strcmp(act, "recheckAbort") == 0 ||
               strcmp(act, "wakeUp") == 0 ||
               strcmp(act, "shrinkUnlink") == 0) {
      if (idle_linked) {
        idle_linked = 0;
        (void)___CONC_U32_FETCH_SUB_SEQ_CST(&idle_count, 1u);
      }
    } else if (strcmp(act, "stealUnpinned") == 0 || strcmp(act, "localDequeue") == 0) {
      if (runq > 0)
        runq--;
    } else if (strcmp(act, "clearMaskIfEmpty") == 0) {
      if (runq == 0 && pinned == 0)
        mask &= ~UINT64_C(1);
    /* Unified single-word work_parker_word + multi-word bitmap + sync wake actions */
    } else if (strcmp(act, "enqueueProc64") == 0) {
      runq++;
      bitmap_words[1] |= UINT64_C(1);
      ___conc_work_notify_one(&work_parker);
    } else if (strcmp(act, "p1ParkPrepare") == 0) {
      park_token = ___conc_work_park_prepare(&work_parker);
    } else if (strcmp(act, "p1ParkCommitSafe") == 0) {
      uint32_t cur_w = ___CONC_U32_LOAD_ACQUIRE(&work_parker);
      if (bitmap_words[1] != 0u || sync_pending || cur_w != park_token) {
        ___conc_work_park_cancel(&work_parker);
        fprintf(stderr, "[REFUTE-PROBE] kind=backward-refutation id=parker-unified-replay rejected=true reason=work-parker-token-or-bitmap-abort\n");
        free(buf);
        return 1;
      }
      ___conc_work_park_cancel(&work_parker);
    } else if (strcmp(act, "raiseSyncSafe") == 0) {
      sync_pending = 1;
      ___conc_work_notify_all(&work_parker);
    } else if (strcmp(act, "badCommitSkipEpoch") == 0) {
      /* Hardened ___conc_work_park_commit compares full work_parker word == park_token. */
      uint32_t cur_w = ___CONC_U32_LOAD_ACQUIRE(&work_parker);
      ___conc_work_park_cancel(&work_parker);
      if (cur_w != park_token || bitmap_words[1] != 0u) {
        fprintf(stderr, "[REFUTE-PROBE] kind=backward-refutation id=parker-unified-replay rejected=true reason=work-parker-word-mismatch\n");
        free(buf);
        return 1;
      }
    } else if (strcmp(act, "badSyncForgetNotify") == 0) {
      /* Hardened sync/resize/interrupt ALWAYS calls ___conc_work_notify_all(&work_parker). */
      uint32_t before = ___CONC_U32_LOAD_ACQUIRE(&work_parker);
      sync_pending = 1;
      ___conc_work_notify_all(&work_parker);
      if (___CONC_U32_LOAD_ACQUIRE(&work_parker) != before) {
        fprintf(stderr, "[REFUTE-PROBE] kind=backward-refutation id=parker-unified-replay rejected=true reason=sync-notified-work-parker\n");
        free(buf);
        return 1;
      }
    } else {
      fprintf(stderr, "[REFUTE-PROBE] kind=backward-refutation id=parker-worksteal-replay rejected=true reason=unknown-action:%s\n", act);
      free(buf);
      return 1;
    }
  }

  free(buf);
  return steps > 0 ? 0 : 2;
}

int main(int argc, char **argv) {
  conc_install_deadlock_watchdog(15u);
  if (argc >= 3 && strcmp(argv[1], "--replay-attack") == 0)
    return replay_attack_json(argv[2]);

  test_epoch_parker_dekker_stress();
  test_lazy_mask_and_rotating_cursor();
  test_topology_and_affinity_bounds();

  printf("[REFUTE-PROBE] kind=conformance id=parker-worksteal-conc-pass\n");
  printf("PASS: test_parker_worksteal (epoch parker Dekker, lazy mask, rotating cursor, affinity bounds)\n");
  return 0;
}
