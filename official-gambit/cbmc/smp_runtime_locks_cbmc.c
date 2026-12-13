#include <assert.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

extern int nondet_int(void);
extern unsigned int nondet_uint(void);
extern size_t nondet_size(void);

int main(void) {
  /* 19. Atomic ##will-execute! CAS claim on action before zapping testator:
   *     Two processors racing on the same live will execute the action at most
   *     once and the unique winner observes the intact testator. */
  {
    int will_action = 1;
    int will_testator = 77;
    int p0_action = will_action;
    int p0_testator = will_testator;
    int p1_action = will_action;
    int p1_testator = will_testator;
    int runs = 0;
    int seen_testator = 0;
#ifdef MUTANT_WILL_EXECUTE_NONATOMIC
    if (p0_action) { will_testator = 0; will_action = 0; runs++; seen_testator = p0_testator; }
    if (p1_action) { will_testator = 0; will_action = 0; runs++; seen_testator = p1_testator; }
#else
    if (p0_action && will_action == p0_action) {
      will_action = 0;
      will_testator = 0;
      runs++;
      seen_testator = p0_testator;
    }
    if (p1_action && will_action == p1_action) {
      will_action = 0;
      will_testator = 0;
      runs++;
      seen_testator = p1_testator;
    }
#endif
    assert(runs == 1);
    assert(seen_testator == 77);
    assert(will_action == 0 && will_testator == 0);
  }

  /* 20. ##gc-final-will-registry! CAS compaction vs concurrent ##execute-final-wills!:
   *     CAS compaction never exposes an empty-registry gap to exit drain. */
  {
    int reg_live = 1;
    int reg_ver = 1;
    int snap_ver = reg_ver;
    int snap_live = reg_live;
#ifdef MUTANT_FINAL_WILL_REGISTRY_TAKE_ALL_GAP
    reg_live = 0; /* premature take-all before re-push */
#endif
    /* Concurrent ##execute-final-wills! runs here */
    int exit_got_live = reg_live;
    reg_live = 0;
    reg_ver = 2;
    /* Compaction attempts CAS(reg_ver == snap_ver) -> fails because reg_ver == 2 */
    if (reg_ver == snap_ver) {
      reg_live = snap_live;
    }
    assert(exit_got_live == 1);
    assert(reg_live == 0);
  }

  /* 21. ##exit-cleanup CAS & ##user-interrupt-pending-box CAS:
   *     No double exit cleanup and no blind overwrite of a concurrent deferred interrupt. */
  {
    int cleaning = 0;
    int cleanup_count = 0;
    int r0 = cleaning, r1 = cleaning;
#ifdef MUTANT_EXIT_CLEANUP_NONATOMIC
    if (!r0) { cleaning = 1; cleanup_count++; }
    if (!r1) { cleaning = 1; cleanup_count++; }
#else
    if (!r0 && cleaning == 0) { cleaning = 1; cleanup_count++; }
    if (!r1 && cleaning == 0) { cleaning = 1; cleanup_count++; }
#endif
    assert(cleanup_count == 1);

    int pending = 0;
    int saw_pending = pending; /* P0 observes false */
    pending = 1;               /* P1 runs ##defer-user-interrupts */
#ifdef MUTANT_USER_INTR_BLIND_CLEAR
    pending = 0;               /* P0 blindly clears -> loses P1's interrupt! */
#else
    if (saw_pending && pending == 1) pending = 0;
#endif
    assert(pending == 1);
  }

  /* 22. ##reciprocal-cache-box non-blocking CAS exclusive ownership & monotonic precision:
   *     Acquiring inside dynwind prevents cache leak on async abort, and storing only
   *     higher-precision reciprocals prevents stale downgrade. */
  {
    int box_has_table = 1;
    int dynwind_armed = 0;
    int owned = 0;
#ifdef MUTANT_RCACHE_CAS_BEFORE_DYNWIND
    if (box_has_table) { box_has_table = 0; owned = 1; }
    /* Async thread-terminate! fires before dynwind frame is installed -> leak! */
    if (dynwind_armed && owned) { owned = 0; box_has_table = 1; }
#else
    dynwind_armed = 1;
    if (box_has_table) { box_has_table = 0; owned = 1; }
    if (dynwind_armed && owned) { owned = 0; box_has_table = 1; }
#endif
    assert(box_has_table == 1);

    int cached_bits = 200;
    int stale_bits = 50;
#ifdef MUTANT_RCACHE_PRECISION_DOWNGRADE
    cached_bits = stale_bits;
#else
    if (cached_bits < stale_bits) cached_bits = stale_bits;
#endif
    assert(cached_bits == 200);
  }

  /* 23. Runtime handler-table CAS spinlock:
   *     Prevents concurrent ##table-ref / ##table-set! (and ##table-rehash!) races. */
  {
    int lock = 0;
    int active = 0;
    int race = 0;
#ifdef MUTANT_HANDLER_TABLE_UNLOCKED
    active++;
    if (active > 1) race = 1;
    active++;
    if (active > 1) race = 1;
#else
    if (lock == 0) {
      lock = 1;
      active++;
      if (active > 1) race = 1;
      active--;
      lock = 0;
    }
    if (lock == 0) {
      lock = 1;
      active++;
      if (active > 1) race = 1;
      active--;
      lock = 0;
    }
#endif
    assert(race == 0);
    assert(lock == 0);
  }

  /* 24. Per-family OS database leaf mutexes:
   *     Both ___os_user_info and ___os_user_name share user_info_mut and unlock on error/OOM. */
  {
    int user_mut = 0;
    int active_passwd_readers = 0;
    int passwd_race = 0;
    int oom_err = nondet_int() & 1;

    /* Thread 0: ___os_user_info acquires user_info_mut */
    user_mut = 1;
    active_passwd_readers++;

#ifdef MUTANT_OS_USER_NAME_UNLOCKED
    /* Thread 1: ___os_user_name calls getpwuid() without user_info_mut! */
    active_passwd_readers++;
    if (active_passwd_readers > 1) passwd_race = 1;
    active_passwd_readers--;
#else
    /* Thread 1 waits until user_mut == 0 before calling getpwuid(). */
#endif

    /* Thread 0 reaches single done: exit path (normal or OOM error) */
    active_passwd_readers--;
    if (oom_err || !oom_err) {
      user_mut = 0;
    }

    /* Thread 1 now acquires user_info_mut cleanly */
    if (user_mut == 0) {
      user_mut = 1;
      active_passwd_readers++;
      if (active_passwd_readers > 1) passwd_race = 1;
      active_passwd_readers--;
      user_mut = 0;
    }
    assert(passwd_race == 0);
    assert(user_mut == 0);
  }

  /* 25. Win32 heartbeat mask atomic nesting counter & heartbeat_mut interval consistency */
  {
    int p1_masked = 0;
    int p2_masked = 0;
    int mask_count = 0;
    int bool_enabled = 1;
    int s1 = 1, s2 = 1;

    /* Overlapping mask begin on P1 then P2, end on P1 then P2 */
    p1_masked = 1;
#ifdef MUTANT_WIN32_HEARTBEAT_BOOL_MASK
    s1 = bool_enabled; bool_enabled = 0;
#else
    mask_count++;
#endif
    p2_masked = 1;
#ifdef MUTANT_WIN32_HEARTBEAT_BOOL_MASK
    s2 = bool_enabled; bool_enabled = 0;
#else
    mask_count++;
#endif
    p1_masked = 0;
#ifdef MUTANT_WIN32_HEARTBEAT_BOOL_MASK
    bool_enabled = s1;
#else
    mask_count--;
#endif
    /* While P2 is still masked, heartbeat MUST remain suppressed */
#ifdef MUTANT_WIN32_HEARTBEAT_BOOL_MASK
    assert(bool_enabled == 0);
#else
    assert(mask_count > 0);
#endif
    p2_masked = 0;
#ifdef MUTANT_WIN32_HEARTBEAT_BOOL_MASK
    bool_enabled = s2;
    assert(bool_enabled == 1);
#else
    mask_count--;
    assert(mask_count == 0);
#endif

    /* Interval update serialization under heartbeat_mut */
    int kernel_iv = 1;
    int cached_iv = 1;
    int v1 = 1, v2 = 2;
#ifdef MUTANT_HEARTBEAT_INTERVAL_UNLOCKED
    kernel_iv = v1;
    kernel_iv = v2;
    cached_iv = v2;
    cached_iv = v1;
#else
    /* Serialized by heartbeat_mut */
    kernel_iv = v1;
    cached_iv = v1;
    kernel_iv = v2;
    cached_iv = v2;
#endif
    assert(kernel_iv == cached_iv);
  }

  /* 26. Process CWD serialization under cwd_mut (path_normalize vs set_current_directory) */
  {
    int proc_cwd = 0;
    int saved = 0;
    int norm_res = -1;
    int set_committed = 0;
#ifdef MUTANT_SET_CWD_UNLOCKED
    saved = proc_cwd;
    proc_cwd = 1;           /* normalize chdir(tmpA) */
    proc_cwd = 2;           /* unlocked set_current_directory(dirB)! */
    set_committed = 1;
    norm_res = proc_cwd;    /* corrupted: observes dirB instead of tmpA */
    proc_cwd = saved;       /* clobbers dirB back to 0! */
#else
    /* Serialized under cwd_mut: normalize finishes before set_current_directory */
    saved = proc_cwd;
    proc_cwd = 1;
    norm_res = proc_cwd;
    proc_cwd = saved;
    proc_cwd = 2;
    set_committed = 1;
#endif
    assert(norm_res == 1);
    assert(!set_committed || proc_cwd == 2);
  }

  /* 27. TTY mode_save_stack serialization under mode_save_stack_mut */
  {
    int active_reversers = 0;
    int max_concurrent_reversers = 0;
#ifdef MUTANT_TTY_STACK_UNLOCKED_REVERSAL
    /* Two cores reverse mode_save_stack pointers simultaneously */
    active_reversers++;
    active_reversers++;
    if (active_reversers > max_concurrent_reversers)
      max_concurrent_reversers = active_reversers;
    active_reversers--;
    active_reversers--;
#else
    /* Serialized by mode_save_stack_mut */
    active_reversers++;
    if (active_reversers > max_concurrent_reversers)
      max_concurrent_reversers = active_reversers;
    active_reversers--;
    active_reversers++;
    if (active_reversers > max_concurrent_reversers)
      max_concurrent_reversers = active_reversers;
    active_reversers--;
#endif
    assert(max_concurrent_reversers <= 1);
    assert(active_reversers == 0);
  }

  /* 28. Async-signal-safe SIGWINCH & SIGCONT monotonic epoch handshake */
  {
    int list_mid_reversal = 1;
    int mode_stack_mut_held = 1;
    int sigwinch_epoch = 0;
    int dev_last_winch = 0;
    int sigcont_epoch = 0;
    int last_sigcont = 0;
    int signal_touched_stack = 0;
    int signal_reentered_lock = 0;

    /* SIGWINCH fires while a core is mid-reversal */
#ifdef MUTANT_SIGWINCH_WALKS_REVERSING_STACK
    if (list_mid_reversal) signal_touched_stack = 1;
#else
    sigwinch_epoch++;
#endif

    /* SIGCONT fires while a core holds mode_save_stack_mut */
#ifdef MUTANT_SIGCONT_DIRECT_RESTORE_IN_SIGNAL
    if (mode_stack_mut_held) signal_reentered_lock = 1;
#else
    sigcont_epoch++;
#endif

    /* Consumer snapshots before ioctl; a second SIGWINCH arrives mid-ioctl */
    int snap = sigwinch_epoch;
    sigwinch_epoch++;
    dev_last_winch = snap;

    assert(signal_touched_stack == 0);
    assert(signal_reentered_lock == 0);
    /* Second SIGWINCH is NOT lost because sigwinch_epoch != dev_last_winch */
    assert(dev_last_winch != sigwinch_epoch);
    assert(last_sigcont != sigcont_epoch);
  }

  /* 29. Scheduler context-switch break-frame stack-limit poll (##thread-resume-execution!) */
  {
    const int MSECTION_WORDS = 32;
    const int FUDGE_WORDS = 8;
    const int BREAK_FRAME_WORDS = 4;
    int stack_break = MSECTION_WORDS;
    for (int sw = 0; sw < 12; sw++) {
      stack_break -= BREAK_FRAME_WORDS;
      assert(stack_break >= 0); /* must never smash stack_msection->next below base[0] */
#ifndef MUTANT_THREAD_RESUME_NO_STACK_POLL
      if (stack_break < FUDGE_WORDS) {
        stack_break = MSECTION_WORDS; /* ___stack_limit allocates fresh stack msection */
      }
#endif
    }
    assert(stack_break >= 0);
  }

  /* 30. ___cleanup unlocks ___GSTATE->vm_list_mut before ___MUTEX_DESTROY */
  {
    int vm_list_mut_locked = 0;
    int vm_count = 3;
    vm_list_mut_locked = 1; /* ___MUTEX_LOCK(___GSTATE->vm_list_mut) */
    for (int i = 0; i < vm_count; i++) {
      assert(vm_list_mut_locked == 1); /* ___cleanup_mem_vmstate requires lock held */
    }
#ifndef MUTANT_VM_LIST_DESTROY_LOCKED
    vm_list_mut_locked = 0; /* ___MUTEX_UNLOCK(___GSTATE->vm_list_mut) */
#endif
    /* POSIX pthread_mutex_destroy requires unlocked mutex */
    assert(vm_list_mut_locked == 0);
  }

  /* 31. Device condvar btq-deq detach + broadcast serialized under condvar -> processor */
  {
    int cv_locked = 0;
    int p0_locked = 0;
    int p0_has_cv = 1;
    int p1_has_cv = 0;
    int cv_prev = 1; /* 1 = P0, 2 = P1, 0 = self */
    int cv_next = 1;
#ifdef MUTANT_DEVICE_CONDVAR_UNLOCKED_DETACH
    /* Pre-fix: P0 detaches without holding cv_lock or p0_lock; P1 splices mid-init */
    p0_has_cv = 0;
    cv_prev = 0;
    /* P1 sees cv_prev == 0, splices into P1 */
    p1_has_cv = 1;
    cv_prev = 2;
    cv_next = 2;
    /* P0 finishes second store of macro-btq-deq-init! -> severs P1's list! */
    cv_next = 0;
#else
    /* Fixed: P0 locks condvar -> P0, detaches atomically, unlocks P0, signals, unlocks condvar */
    cv_locked = 1;
    p0_locked = 1;
    assert(cv_locked == 1 && p0_locked == 1);
    p0_has_cv = 0;
    cv_prev = 0;
    cv_next = 0;
    p0_locked = 0;
    /* Broadcast runs while cv_locked == 1, then unlocks condvar */
    cv_locked = 0;
    /* Only now can P1 acquire cv_locked and splice cleanly into P1 */
    cv_locked = 1;
    if (cv_prev == 0) {
      p1_has_cv = 1;
      cv_prev = 2;
      cv_next = 2;
    }
    cv_locked = 0;
#endif
    assert(!(p0_has_cv && p1_has_cv));
    assert(!p1_has_cv || (cv_prev == 2 && cv_next == 2));
  }


  return 0;
}
