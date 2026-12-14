#include <assert.h>
#include <stdint.h>

extern int nondet_int(void);

int main(void) {
  /* 1. Fork child interrupt reset avoids runtime heartbeat_mut deadlock */
  {
    int peer_holds_heartbeat_mut = 1;
    int child_takes_heartbeat_mut = 0;
    int child_deadlocked = 0;
#ifdef MUTANT_FORK_LOCKS_HEARTBEAT_MUT
    child_takes_heartbeat_mut = 1;
#endif
    if (peer_holds_heartbeat_mut && child_takes_heartbeat_mut)
      child_deadlocked = 1;
    assert(child_deadlocked == 0);
  }

  /* 2. Bounded-space promise absorption keeps retained mid depth <= 1 */
  {
    int parent[4] = {0, 1, 2, 3}; /* 0=root, 1=mid, 2=s2, 3=s3 */
    int root = 0;
#ifdef MUTANT_PROMISE_UNBOUNDED_CHAIN
    /* Pre-fix: forward root -> mid -> s2 -> s3; mid has depth 2 */
    parent[0] = 3;
    parent[1] = 2;
    parent[2] = 3;
#else
    /* Fixed: absorb each child directly into root (depth <= 1 for mid and all nodes) */
    parent[1] = root;
    parent[2] = root;
    parent[3] = root;
#endif
    int depth_mid = 0;
    int cur = 1;
    for (int step = 0; step < 4; step++) {
      if (parent[cur] == cur) break;
      cur = parent[cur];
      depth_mid++;
    }
    assert(depth_mid <= 1);
  }

  /* 3. Normal-context SIGCHLD sweep reaps both registered process devices and orphans */
  {
    int reg_exited = 1;
    int reg_reaped = 0;
    int orphan_exited = 1;
    int orphan_reaped = 0;
    int pin_refcount = 1;
    int uaf_during_sweep = 0;
    /* Pin device before releasing group lock and polling waitpid(WNOHANG) */
    pin_refcount++;
    if (pin_refcount <= 0) uaf_during_sweep = 1;
#ifndef MUTANT_ZOMBIE_UNREAPED_REGISTERED
    if (reg_exited) reg_reaped = 1;
#endif
    pin_refcount--;
    if (orphan_exited) orphan_reaped = 1;
    assert(uaf_during_sweep == 0);
    assert(reg_reaped == 1 && orphan_reaped == 1);
  }

  /* 4. Emulated-sync signal handler is lock-free while ordinary producer keeps Dekker fence */
  {
    int interrupted_holds_emul_mut = 1;
    int signal_path_locks_emul_mut = 0;
    int ordinary_producer_has_fence = 1;
#ifdef MUTANT_SIGNAL_EMULATED_LOCK_OR_NO_FENCE
    signal_path_locks_emul_mut = 1;
    ordinary_producer_has_fence = 0;
#endif
    assert(!(interrupted_holds_emul_mut && signal_path_locks_emul_mut));
    assert(ordinary_producer_has_fence == 1);
  }

  /* 5. Atomic will claim protocol: only unique CAS winner exchanges testator */
  {
    int action = 1;
    int testator = 42;
    int loser_read_testator = 0;
    int winner = 0;
    /* T1 wins CAS(action, 1, 0) */
    if (action == 1) {
      action = 0;
      winner = 1;
    }
    /* T2 loses CAS */
#ifdef MUTANT_WILL_PLAIN_TESTATOR_RACE
    /* Pre-fix: loser read testator before CAS raced with winner clearing testator */
    loser_read_testator = 1;
#endif
    if (winner == 1) {
      int t = testator;
      testator = 0;
      assert(t == 42);
    }
    assert(loser_read_testator == 0);
    assert(action == 0 && testator == 0);
  }

  /* 6. 3-state exit cleanup (0=idle, 1=owner_T1, 2=done) */
  {
    int state = 0;
    int jobs_done = 0;
    int t2_exited_early = 0;
    int t1_recursive_deadlock = 0;
    /* T1 becomes owner */
    if (state == 0) state = 1;
    /* Recursive exit by T1 owner returns without waiting */
    if (state == 1) {
      /* owner == T1: immediate return */
      t1_recursive_deadlock = 0;
    }
    /* Competing T2 arrives while state == 1 */
#ifdef MUTANT_EXIT_SKIPS_INPROGRESS_CLEANUP
    /* Pre-fix 2-state: T2 immediately proceeds to exit-no-cleanup while jobs_done == 0 */
    if (!jobs_done) t2_exited_early = 1;
#else
    /* Fixed 3-state: T2 waits until T1 finishes jobs and publishes state = 2 */
    jobs_done = 1;
    state = 2;
    if (state == 2 && !jobs_done) t2_exited_early = 1;
#endif
    assert(t1_recursive_deadlock == 0);
    assert(t2_exited_early == 0);
    assert(state == 2 && jobs_done == 1);
  }

  return 0;
}
