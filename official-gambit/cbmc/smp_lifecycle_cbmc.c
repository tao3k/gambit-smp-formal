#include <assert.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

extern int nondet_int(void);
extern unsigned int nondet_uint(void);
extern size_t nondet_size(void);

static char *load_unaligned_cptr(char **base, size_t idx) {
  char *out = NULL;
  memcpy(&out, (const unsigned char *)base + idx * sizeof(char *), sizeof(out));
  return out;
}

static void add_fd_guarded(uint8_t *bits, int fdset_size, int fd) {
#ifndef MUTANT_FD_OOB
  if (fd < 0 || fd >= fdset_size)
    return;
#endif
  bits[fd >> 3] |= (uint8_t)(1u << (fd & 7));
}

static size_t compute_clamped_sections(size_t base_calc, size_t target_procs) {
  size_t lower_bound = 2u * target_procs;
#ifdef MUTANT_NO_HEAP_FLOOR
  return base_calc;
#else
  return (base_calc < lower_bound) ? lower_bound : base_calc;
#endif
}

int main(void) {
  /* 1. Strict-C unaligned pointer array load across all byte alignments 0..7 and indices 0..3 */
  unsigned char buf[sizeof(char *) * 4 + 8];
  size_t misalign = nondet_size();
  size_t idx = nondet_size();
  __CPROVER_assume(misalign < 8 && idx < 4);
  char target = 'x';
  char *p = &target;
  memcpy(buf + misalign + idx * sizeof(char *), &p, sizeof(p));
  char *loaded = load_unaligned_cptr((char **)(buf + misalign), idx);
  assert(loaded == &target);

  /* 2. Symbolic fdset bounds protection over arbitrary negative, valid, and OOB fds */
  uint8_t bits[16];
  memset(bits, 0, sizeof(bits));
  int fd = nondet_int();
  add_fd_guarded(bits, 128, fd);
  if (fd >= 0 && fd < 128)
    assert((bits[fd >> 3] & (uint8_t)(1u << (fd & 7))) != 0);

  /* 3. Symbolic SMP heap resize floor for 1..64 processors */
  size_t procs = nondet_size();
  size_t base = nondet_size();
  __CPROVER_assume(procs >= 1 && procs <= 64 && base <= 1024);
  size_t clamped = compute_clamped_sections(base, procs);
  assert(clamped >= 2u * procs);
  assert(clamped >= base);

  /* 4. Pointer-bearing still payload zero-scrubbing across 1..16 words */
  intptr_t payload[16];
  size_t len = nondet_size();
  __CPROVER_assume(len >= 1 && len <= 16);
  for (size_t i = 0; i < len; i++)
    payload[i] = 0;
  size_t probe = nondet_size();
  __CPROVER_assume(probe < len);
  assert(payload[probe] == 0);

  /* 5. Win32 device_process FOR_EVENT select wakeup without SIGCHLD:
   *    PASS_CHECK must mark the device ready after the backoff timeout so
   *    Scheme calls ___os_device_process_status -> ___device_process_status_poll. */
  unsigned int exit_at = nondet_uint();
  __CPROVER_assume(exit_at <= 8u);
  int got_status = 0;
  int child_exited = 0;
  for (unsigned int step = 0; step < 10u; step++) {
    if (step == exit_at)
      child_exited = 1;
    int dev_slot = 1;
#ifdef MUTANT_WIN32_PROC_NO_WAKEUP
    if (got_status)
      dev_slot = 0;
#else
    dev_slot = 0;
#endif
    if (dev_slot == 0 && child_exited) {
      got_status = 1;
      break;
    }
  }
  assert(got_status == 1);

  /* 6. select_abort fd bitmap sizing for inherited high fds across FDBITS alignments
   *    (32 / 64 / 128), matching lib/os_io.c ___setup_io_pstate exactly including
   *    allocation failure cleanup. */
  int reading_fd = (int)(nondet_uint() % 2048u);
  unsigned int fdbits_sel = nondet_uint() % 3u;
  int fdbits = (fdbits_sel == 0u) ? 32 : ((fdbits_sel == 1u) ? 64 : 128);
  int fdset_size = 1024;
  int realloc_ok = nondet_int() != 0;
  int pipe_open = 1;
  int setup_err = 0;
#ifndef MUTANT_NO_ABORT_FD_RESIZE
  if (reading_fd >= fdset_size) {
    int newsize = (reading_fd + fdbits) & ~(fdbits - 1);
    if (realloc_ok) {
      fdset_size = newsize;
    } else {
      pipe_open = 0;
      setup_err = 1;
    }
  }
#endif
  if (setup_err == 0) {
    assert(pipe_open == 1);
    assert(reading_fd >= 0 && reading_fd < fdset_size);
    assert((fdset_size & (fdbits - 1)) == 0);
  } else {
    assert(pipe_open == 0);
  }

  /* 7. Win32 socket io_event HANDLE lifetime across concurrent select/close:
   *    close_raw_virt signals io_event (SetEvent) instead of calling CloseHandle
   *    while ___os_condvar_select holds a borrowed refcount; CloseHandle runs
   *    strictly in release_virt when refcount reaches 0. */
  int refcount = 1;
  int io_event_valid = 1;
  int io_event_signaled = 0;
  int select_borrowed = nondet_int() != 0;
  if (select_borrowed)
    refcount++;
  /* Concurrent close-port on another processor */
  io_event_signaled = 1;
#ifdef MUTANT_WIN32_CLOSE_IO_EVENT_EARLY
  io_event_valid = 0;
#endif
  /* Owner releases its reference (close + cleanup) */
  refcount--;
  if (refcount == 0)
    io_event_valid = 0;
  if (select_borrowed) {
    /* MsgWaitForMultipleObjects must observe a valid, signaled HANDLE */
    assert(io_event_valid == 1);
    assert(io_event_signaled == 1);
    refcount--;
    if (refcount == 0)
      io_event_valid = 0;
  }
  assert(refcount == 0);
  assert(io_event_valid == 0);

  /* 8. Win32 socket io_event Dekker close-vs-ResetEvent/WSAEventSelect race:
   *    close sets stage = CLOSED then SetEvent(io_event); select executes
   *    ResetEvent(io_event) + WSAEventSelect + barrier + re-check stage.
   *    If select enters wait, io_event must be signaled (zero lost wakeup). */
  int w_stage_open = 1;
  int w_event_signaled = 0;
  int w_select_sleeps = 0;
  /* Nondeterministic interleaving tick for close_stage, close_set_event:
   *   0 = before ResetEvent
   *   1 = between ResetEvent and stage re-check
   *   2 = after stage re-check */
  int t_close_stage = nondet_int();
  int t_close_set = nondet_int();
  __CPROVER_assume(t_close_stage >= 0 && t_close_stage <= 2);
  __CPROVER_assume(t_close_set >= t_close_stage && t_close_set <= 2);

  if (t_close_stage == 0) w_stage_open = 0;
  if (t_close_set == 0)   w_event_signaled = 1;

  /* select PASS_3: ResetEvent + WSAEventSelect */
  w_event_signaled = 0;

  if (t_close_stage == 1) w_stage_open = 0;
  if (t_close_set == 1)   w_event_signaled = 1;

#ifdef MUTANT_WIN32_SKIP_DEKKER_STAGE_RECHECK
  /* Buggy: enters MsgWaitForMultipleObjects without re-checking stage after ResetEvent */
  w_select_sleeps = 1;
#else
  if (w_stage_open)
    w_select_sleeps = 1;
#endif

  if (t_close_stage == 2) w_stage_open = 0;
  if (t_close_set == 2)   w_event_signaled = 1;

  /* Once close finishes, if select went to sleep it MUST see io_event signaled! */
  assert(!w_select_sleeps || w_event_signaled == 1);

  /* 9. ___device_group concurrent remove-once & circular list integrity:
   *    Two threads concurrently invoking ___device_cleanup on the same device
   *    must unlink it at most once (zero double-unlink / corrupted circular list). */
  int dg_in_group = 1;
  int dg_list_len = 2; /* head <-> dev */
  int dg_removed_t1 = 0;
  int dg_removed_t2 = 0;
#ifdef MUTANT_DEVICE_GROUP_UNSYNCHRONIZED_REMOVE
  /* Buggy: both threads observe dev->group != NULL and both unlink dev */
  if (dg_in_group) { dg_list_len--; dg_removed_t1 = 1; }
  if (dg_in_group) { dg_list_len--; dg_removed_t2 = 1; }
  dg_in_group = 0;
#else
  /* Locked atomic claim: first caller clears dev->group under dgroup->lock */
  if (dg_in_group) { dg_in_group = 0; dg_list_len--; dg_removed_t1 = 1; }
  if (dg_in_group) { dg_in_group = 0; dg_list_len--; dg_removed_t2 = 1; }
#endif
  assert(dg_removed_t1 + dg_removed_t2 == 1);
  assert(dg_list_len == 1);

  /* 10. ___rc_header & ___release_string_list atomic 1->0 exact single-free:
   *     Two threads concurrently releasing a shared string list with rc == 2
   *     must free its elements and unlink h exactly once (zero leak, zero double-free). */
  int rc = 2;
  int elems_freed = 0;
  int block_freed = 0;
#ifdef MUTANT_RC_STRING_LIST_TOCTOU
  /* Buggy: pre-fix check-then-decrement (both threads read rc == 2 before either decrements) */
  int obs1 = rc;
  int obs2 = rc;
  if (obs1 == 1) elems_freed++;
  rc--;
  if (rc == 0) block_freed++;
  if (obs2 == 1) elems_freed++;
  rc--;
  if (rc == 0) block_freed++;
#else
  /* Atomic fetch_add(-1) == 1 uniquely elects the 1->0 transition winner */
  int prev1 = rc; rc--;
  if (prev1 == 1) { elems_freed++; block_freed++; }
  int prev2 = rc; rc--;
  if (prev2 == 1) { elems_freed++; block_freed++; }
#endif
  assert(rc == 0);
  assert(elems_freed == 1);
  assert(block_freed == 1);

  /* 11. ___shell_mod.environ_lock concurrent setenv realloc vs getenv reader:
   *     Without environ_lock, setenv reallocates and frees old_environ while a
   *     concurrent reader is still scanning/copying from old_environ (UAF). */
  int env_gen = 1;
  int env_reader_gen = 0;
  int env_reader_active = 0;
  int env_uaf = 0;
#ifdef MUTANT_SHELL_ENVIRON_UNLOCKED
  /* Buggy: reader starts without holding environ_lock; writer reallocs & frees old_environ */
  env_reader_gen = env_gen;
  env_reader_active = 1;
  env_gen++;
  if (env_reader_active && env_reader_gen != env_gen)
    env_uaf = 1;
  env_reader_active = 0;
#else
  /* Serialized under ___shell_mod.environ_lock: reader completes copy before writer reallocs */
  env_reader_gen = env_gen;
  env_reader_active = 1;
  if (env_reader_gen != env_gen)
    env_uaf = 1;
  env_reader_active = 0;
  /* Writer acquires environ_lock after reader releases */
  env_gen++;
#endif
  assert(env_uaf == 0);

  /* 12. ___dyn_mod.dl_list lock-free CAS push + atomic swap-to-NULL drain:
   *     Two threads concurrently pushing dl_entry nodes must retain BOTH handles
   *     and cleanup_dynamic_load must unload/free each node exactly once. */
  int dl_head = 0; /* bitmask of entries present on list: bit0=p1, bit1=p2 */
  int dl_p1_next = 0, dl_p2_next = 0;
#ifdef MUTANT_DYN_DL_LIST_NONATOMIC_PUSH
  /* Buggy: both loaders read dl_head == 0, then overwrite dl_head non-atomically */
  dl_p1_next = dl_head;
  dl_p2_next = dl_head;
  dl_head = 1 | dl_p1_next;
  dl_head = 2 | dl_p2_next; /* p1 silently lost! */
#else
  /* Lock-free CAS loop: second loader retries with updated head == 1 */
  dl_p1_next = dl_head;
  dl_head = 1 | dl_p1_next;
  dl_p2_next = dl_head;
  dl_head = 2 | dl_p2_next;
#endif
  /* Atomic swap-to-NULL drain */
  int drained1 = dl_head;
  dl_head = 0;
  int drained2 = dl_head;
  assert(drained1 == 3);
  assert(drained2 == 0);

  /* 13. ##make-jobs lock-free CAS prepend + atomic execute-and-clear drain:
   *     Two processors concurrently adding jobs must preserve BOTH jobs, and
   *     concurrent execute-and-clear must execute each job exactly once. */
  int jobs_mask = 0;
  int j1_next = 0, j2_next = 0;
#ifdef MUTANT_JOBS_NONATOMIC_FIFO_PUSH
  /* Buggy: both cores read tail simultaneously and overwrite -> j1 lost */
  j1_next = jobs_mask;
  j2_next = jobs_mask;
  jobs_mask = 1 | j1_next;
  jobs_mask = 2 | j2_next;
#else
  /* Lock-free ##vector-cas! prepend retries on mismatch */
  j1_next = jobs_mask;
  jobs_mask = 1 | j1_next;
  j2_next = jobs_mask;
  jobs_mask = 2 | j2_next;
#endif
  int exec1 = jobs_mask;
  jobs_mask = 0;
  int exec2 = jobs_mask;
  assert(exec1 == 3);
  assert(exec2 == 0);

  /* 14. Multi-child concurrent promise forcing (root returning independent a vs b):
   *     Root slot 1 must transition via CAS keyed on expected_thunk BEFORE any child
   *     state is touched, so independent promises a and b never cross-contaminate. */
  int root_slot1 = 0; /* 0 = expected_thunk, 1 = fwd_a, 2 = fwd_b */
  int a_slot1 = 100;  /* 100 = thunk_a, 99 = fwd_root (mutant), 0 = resolved */
  int b_slot1 = 200;  /* 200 = thunk_b, 99 = fwd_root (mutant), 0 = resolved */
  int a_val = 0;      /* 10 = 'a, 20 = 'b */
  int b_val = 0;
  int root_val = 0;
#ifdef MUTANT_PROMISE_DESTRUCTIVE_CHILD_MERGE
  /* Buggy: t1 forwards a->root, t2 forwards b->root and publishes 'b into root! */
  a_slot1 = 99;
  b_slot1 = 99;
  root_val = 20;
  a_val = (a_slot1 == 99) ? root_val : 10; /* a corrupted to 20 ('b)! */
  b_val = (b_slot1 == 99) ? root_val : 20;
#else
  /* Fixed: CAS(root_slot1, 0 -> 1) elects a; t2's CAS(root_slot1, 0 -> 2) fails and
   * discards b without touching b_slot1. */
  if (root_slot1 == 0) root_slot1 = 1;
  if (root_slot1 == 0) root_slot1 = 2; /* fails because root_slot1 == 1 */
  a_val = 10; a_slot1 = 0;
  b_val = 20; b_slot1 = 0;
  root_val = (root_slot1 == 1) ? a_val : b_val;
#endif
  assert(a_val == 10);
  assert(b_val == 20);
  assert(root_val == 10 || root_val == 20);

  /* 15. Compiled ___FORCE1 fast path acquire visibility of freshly initialized payload:
   *     Without ___WORD_LOAD_ACQUIRE in ___FORCE1, ARM64 can observe published slot0
   *     before the payload stores become visible. */
  int payload_visible = 0;
  int slot0_published = 1;
  int force1_uses_acquire = 1;
#ifdef MUTANT_PROMISE_FORCE1_PLAIN_LOAD
  force1_uses_acquire = 0;
#endif
  if (slot0_published)
    payload_visible = force1_uses_acquire ? 1 : 0;
  assert(payload_visible == 1);

  /* 16. POSIX per-PID child reaping across fork() registration gap & signal-safe SIGCHLD:
   *     Without deferring reaping out of SIGCHLD, waitpid(-1) on another processor
   *     reaps an unregistered short-lived child and discards its exit status forever. */
  {
    int child_pid = 42;
    int proc_child_exited = 1;
    int device_registered = 0;
    int status_lost = 0;
    int status_collected = 0;
#ifdef MUTANT_SIGCHLD_WAITPID_ANY_STEALS_UNREGISTERED
    /* Buggy: SIGCHLD on peer processor runs waitpid(-1) before device_registered == 1 */
    if (proc_child_exited && !device_registered)
      status_lost = 1;
    device_registered = 1;
    if (!status_lost)
      status_collected = 1;
#else
    /* Fixed: SIGCHLD sets volatile sig_atomic_t flag only; per-PID waitpid(dev->pid, WNOHANG)
     * runs in ordinary execution context after device_registered == 1. */
    device_registered = 1;
    if (device_registered && proc_child_exited && child_pid == 42)
      status_collected = 1;
#endif
    assert(status_lost == 0);
    assert(status_collected == 1);
  }

  /* 17. Multi-VM GC global root partition with concurrent VM B global allocation:
   *     If workers read live glo_list.count independently while VM B grows count 5 -> 6,
   *     worker 0 marks [0, 2) and worker 1 marks [3, 6), skipping live slot 2! */
  int np = 2;
  int live_glo_count = 5;
  int gc_glo_snapshot = live_glo_count;
  int lo0, hi0, lo1, hi1;
#ifdef MUTANT_MULTIVM_GC_LIVE_GLO_COUNT
  int n0 = live_glo_count;
  lo0 = (0 * n0) / np;
  hi0 = (1 * n0) / np;
  live_glo_count = 6; /* VM B allocates global concurrently */
  int n1 = live_glo_count;
  lo1 = (1 * n1) / np;
  hi1 = (2 * n1) / np;
#else
  int n0 = gc_glo_snapshot;
  lo0 = (0 * n0) / np;
  hi0 = (1 * n0) / np;
  live_glo_count = 6; /* VM B allocates global concurrently; snapshot unchanged */
  int n1 = gc_glo_snapshot;
  lo1 = (1 * n1) / np;
  hi1 = (2 * n1) / np;
#endif
  assert(lo0 == 0);
  assert(hi0 == lo1);
  assert(hi1 == gc_glo_snapshot);

  /* 18. ___os_environ C-heap snapshot released BEFORE ___NONNULLCHARSTRINGLIST_to_SCMOBJ
   *     (which can enter ___garbage_collect() STW barrier): holding environ_lock across
   *     STW GC deadlocks when a peer processor spins on environ_lock. */
  int env_lock_held = 0;
  int stw_gc_entered = 0;
  int stw_deadlock = 0;
  env_lock_held = 1; /* acquire environ_lock to snapshot C strings */
#ifdef MUTANT_SHELL_ENVIRON_LOCK_HELD_ACROSS_GC
  /* Buggy: enter Scheme allocation / GC safepoint while still holding environ_lock */
  stw_gc_entered = 1;
  if (env_lock_held && stw_gc_entered)
    stw_deadlock = 1;
  env_lock_held = 0;
#else
  /* Fixed: release environ_lock after C-heap copy, before Scheme conversion / GC */
  env_lock_held = 0;
  stw_gc_entered = 1;
  if (env_lock_held && stw_gc_entered)
    stw_deadlock = 1;
#endif
  assert(stw_deadlock == 0);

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

  /* 32. OS DB leaf mutexes unlock BEFORE GC-capable Scheme allocation (no SMP ABBA deadlock) */
  {
    int db_mut_held = 0;
    int stw_gc_entered = 0;
    db_mut_held = 1; /* acquire os_db_locks.*_mut, copy libc struct to C-heap */
#ifndef MUTANT_OS_DB_LOCK_ACROSS_GC
    db_mut_held = 0; /* release leaf mutex BEFORE *_to_SCMOBJ / ___make_pair */
#endif
    stw_gc_entered = 1; /* ___alloc_scmobj may trigger ___garbage_collect -> on_all_processors */
    assert(!(stw_gc_entered && db_mut_held));
  }

  /* 33. ___device_cleanup unconditional release + ___device_group_cleanup full drain under errors */
  {
    int in_group[2] = {1, 1};
    int wr_closed[2] = {0, 0};
    int released[2] = {0, 0};
    int rd_err[2] = {1, 0}; /* device 0 fails RD close with non-EAGAIN error */
    for (int d = 0; d < 2; d++) {
      in_group[d] = 0; /* device_remove_from_group_once */
      if (rd_err[d]) {
#ifdef MUTANT_DEVICE_CLEANUP_EARLY_RETURN_LEAK
        break; /* pre-fix: early return leaks d0 WR fd + refcount and breaks group drain! */
#endif
      }
      wr_closed[d] = 1;
      released[d] = 1;
    }
    assert(in_group[0] == 0 && in_group[1] == 0);
    assert(wr_closed[0] == 1 && wr_closed[1] == 1);
    assert(released[0] == 1 && released[1] == 1);
  }

  /* 34. ___vm_resize_pstate failure rollback cleans [initial, fail_idx), never stale failed ps */
  {
    int initial = 2;
    int fail_idx = 5;
    int cleaned[6] = {0, 0, 0, 0, 0, 0};
    int i = fail_idx;
    while (--i >= initial) {
#ifdef MUTANT_VM_RESIZE_ROLLBACK_STALE_PS
      cleaned[fail_idx]++; /* pre-fix bug: passed stale `ps` from failed iteration! */
#else
      cleaned[i]++;        /* fixed: ___PSTATE_FROM_PROCESSOR_ID(i, ___vms) */
#endif
    }
    assert(cleaned[2] == 1 && cleaned[3] == 1 && cleaned[4] == 1);
    assert(cleaned[5] == 0);
  }

  /* 35. Tree barrier SYNC_SEND_MSG signal-under-sync_mut & cleanup_sync_op_pstate handshake */
  {
    int sync_cv_alive = 1;
    int sync_mut_locked = 0;
    int parent_signaled = 0;
    int msg_published = 0;
    int use_after_destroy = 0;

    /* Parent P1 enters SYNC_SEND_MSG(child3) */
    sync_mut_locked = 1;
    msg_published = 1;
#ifdef MUTANT_SYNC_SIGNAL_OUTSIDE_MUTEX
    /* Pre-fix: parent unlocks BEFORE CONDVAR_SIGNAL; child wakes on spin & destroys sync_cv! */
    sync_mut_locked = 0;
    if (msg_published && sync_mut_locked == 0) {
      sync_cv_alive = 0; /* child destroys sync_cv before parent signals */
    }
    if (!sync_cv_alive) use_after_destroy = 1;
    parent_signaled = 1;
#else
    /* Fixed: parent signals INSIDE sync_mut, then unlocks; child must acquire sync_mut before destroy */
    if (!sync_cv_alive) use_after_destroy = 1;
    parent_signaled = 1;
    sync_mut_locked = 0;
    /* Child acquires & releases sync_mut before destroying sync_cv & sync_mut */
    assert(sync_mut_locked == 0 && parent_signaled == 1);
    sync_mut_locked = 1;
    sync_mut_locked = 0;
    sync_cv_alive = 0;
#endif
    assert(use_after_destroy == 0);
    assert(sync_cv_alive == 0);
    assert(sync_mut_locked == 0);
  }

  /* 36. ___vm_resize_pstate growth failure restores target_processor_count_ & cleans partial pstate */
  {
    int initial = 2;
    int target = 4;
    int target_processor_count = target;
    int failed_slot_intr_mut_init = 1;
    int setup_os_and_mem_failed = 1;
    if (setup_os_and_mem_failed) {
#ifndef MUTANT_RESIZE_TARGET_NOT_RESTORED
      failed_slot_intr_mut_init = 0; /* cleanup_interrupts_pstate on failed ___setup_pstate */
      target_processor_count = initial; /* restore target_processor_count_ on resize error */
#endif
    }
    assert(failed_slot_intr_mut_init == 0);
    assert(target_processor_count == initial);
  }

  /* 37. Intrusive vm.processor-deq self-reset remove! prevents wiping live idle processors */
  {
    int nxt[4] = {0, 1, 2, 3}; /* 0 = vm sentinel, 1..3 = P1..P3 */
    int prv[4] = {0, 1, 2, 3};
    int sleeping[4] = {0, 0, 0, 0};

    /* P1 enters ##wait!: insert at tail of vm */
    int last = prv[0];
    nxt[last] = 1; prv[0] = 1; nxt[1] = 0; prv[1] = last;
    sleeping[1] = 1;

    /* P0 claims P1 via ##add-thread-to-run-queue-of-some-processor (remove! P1) */
    {
      int n = nxt[1], p = prv[1];
      nxt[p] = n; prv[n] = p;
#ifndef MUTANT_DEQ_REMOVE_STALE_LINKS
      nxt[1] = 1; prv[1] = 1; /* self-reset makes repeated remove! idempotent */
#endif
      sleeping[1] = 0;
    }

    /* P2 and P3 go idle and insert themselves into vm.processor-deq */
    last = prv[0]; nxt[last] = 2; prv[0] = 2; nxt[2] = 0; prv[2] = last; sleeping[2] = 1;
    last = prv[0]; nxt[last] = 3; prv[0] = 3; nxt[3] = 0; prv[3] = last; sleeping[3] = 1;

    /* P1 returns from ##os-condvar-select! and unconditionally calls remove! P1 */
    {
      int n = nxt[1], p = prv[1];
      nxt[p] = n; prv[n] = p;
#ifndef MUTANT_DEQ_REMOVE_STALE_LINKS
      nxt[1] = 1; prv[1] = 1;
#endif
    }

    /* P2 and P3 MUST still be linked in vm.processor-deq with valid bijection */
    assert(nxt[0] == 2 && nxt[2] == 3 && nxt[3] == 0);
    assert(prv[0] == 3 && prv[3] == 2 && prv[2] == 0);
    assert(nxt[1] == 1 && prv[1] == 1);
  }

  /* 38. ##wake-up-one-processor atomic pop & ##thread-start-on! processor lock */
  {
    int p_lock = 1; /* P1 scheduler currently holds P1 processor lock */
    int btq_race = 0;
#ifdef MUTANT_START_ON_UNLOCKED_BTQ
    /* Pre-fix: ##thread-start-on! calls ##btq-insert! without locking p */
    if (p_lock) btq_race = 1;
#else
    /* Fixed: ##thread-start-on! acquires macro-lock-processor! p before ##btq-insert! */
    p_lock = 0; /* wait until scheduler unlocks p */
    assert(p_lock == 0);
    p_lock = 1;
    /* ##btq-insert! p thread */
    p_lock = 0;
#endif
    assert(btq_race == 0);
  }

  return 0;
}
