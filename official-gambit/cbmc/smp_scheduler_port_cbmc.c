#include <assert.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

extern int nondet_int(void);
extern unsigned int nondet_uint(void);
extern size_t nondet_size(void);

int main(void) {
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

  /* 39. ##output-port-byte-position unlocked force-output + locked wlo==whi recheck */
  {
    int port_mutex = 0;
    int file_off = 0;
    int wbuf_dirty = 1;
    int wbuf_origin = 0;
    int misplaced = 0;

    /* Step 1: ##force-output runs unlocked (no self-deadlock), drains wbuf */
    assert(port_mutex == 0);
    wbuf_dirty = 0;

    /* Concurrent writer slips in between ##force-output and port-mutex lock */
    wbuf_dirty = 1;
    wbuf_origin = file_off;

    /* Step 2: Acquire port-mutex and recheck wlo == whi before seek */
    port_mutex = 1;
#ifdef MUTANT_PORT_SEEK_UNLOCKED_WBUF
    /* Pre-fix: seeks immediately without rechecking dirty wbuf under port-mutex */
    file_off = 1;
    port_mutex = 0;
#else
    if (wbuf_dirty) {
      port_mutex = 0;
      /* Retry ##force-output unlocked */
      assert(port_mutex == 0);
      wbuf_dirty = 0;
      port_mutex = 1;
    }
    assert(wbuf_dirty == 0);
    file_off = 1;
    port_mutex = 0;
#endif
    /* Subsequent flush writes any remaining dirty byte at current file_off */
    if (wbuf_dirty && wbuf_origin != file_off) misplaced = 1;
    assert(misplaced == 0);
    assert(file_off == 1);
  }

  /* 40. OpenSSL want_op initialization + CAS reset preserves concurrent SSL_read update */
  {
    int want_op_inited = 0;
    int want_op = 0; /* FOR_READING */
    int observed = 0;
    int clobbered = 0;
#ifndef MUTANT_TLS_WANT_OP_UNINIT_OR_CLOBBER
    want_op_inited = 1;
    want_op = 0;
#endif
    assert(want_op_inited == 1);
    observed = want_op;
    /* Concurrent SSL_read updates want_op to FOR_WRITING (1) */
    want_op = 1;
#ifdef MUTANT_TLS_WANT_OP_UNINIT_OR_CLOBBER
    want_op = 0; /* blind store clobbers concurrent WANT_WRITE */
#else
    /* CAS reset back to FOR_READING only if unchanged from observed */
    if (want_op == observed) want_op = 0;
#endif
    if (want_op != 1) clobbered = 1;
    assert(clobbered == 0);
  }

  /* 41. Reentrant stack-buffer error_number_to_string_r (no shared static buffer) */
  {
    static int shared_static_code = 0;
    int t1_code = 13;  /* EACCES */
    int t2_code = 22;  /* EINVAL */
    int t1_stack_buf = 0;
    int t2_stack_buf = 0;
#ifdef MUTANT_STATIC_ERR_NUM_BUF
    shared_static_code = t1_code;
    shared_static_code = t2_code; /* T2 overwrites T1's static buffer before T1 copies */
    t1_stack_buf = shared_static_code;
#else
    t1_stack_buf = t1_code;
    t2_stack_buf = t2_code;
    (void)shared_static_code;
    (void)t2_stack_buf;
#endif
    assert(t1_stack_buf == t1_code);
  }

  /* 42. Lock-free ##vector-cas! CTE mutation preserves concurrent macro installs */
  {
    int cte_mask = 0; /* bit 1 = m1, bit 2 = m2 */
    int w1_snap = cte_mask;
    /* Concurrent writer 2 installs m2 via CAS before writer 1 commits */
    cte_mask = cte_mask | 2;
#ifdef MUTANT_CTE_UNLOCKED_RMW
    /* Pre-fix: unlocked ##cte-top-cte-set! overwrites m2 using stale w1_snap */
    cte_mask = w1_snap | 1;
#else
    /* Lock-free CAS retry: detect mismatch, reload, and commit both m1 and m2 */
    if (cte_mask == w1_snap) {
      cte_mask = w1_snap | 1;
    } else {
      w1_snap = cte_mask;
      cte_mask = w1_snap | 1;
    }
#endif
    assert((cte_mask & 1) == 1);
    assert((cte_mask & 2) == 2);
  }

  /* 43. Release/acquire publication of setup_params string/string-list pointers */
  {
    int payload_ready = 0;
    int published_ptr = 0;
    int reader_saw_uninit = 0;
#ifdef MUTANT_SETUP_PARAMS_UNFENCED_PUB
    /* Pre-fix: weak-memory reorder allows pointer visibility before payload */
    published_ptr = 1;
    if (published_ptr != 0 && payload_ready == 0) reader_saw_uninit = 1;
    payload_ready = 1;
#else
    /* Release store publishes pointer strictly after payload initialization */
    payload_ready = 1;
    published_ptr = 1;
    if (published_ptr != 0 && payload_ready == 0) reader_saw_uninit = 1;
#endif
    assert(reader_saw_uninit == 0);
  }

  return 0;
}
