/*
 * CBMC bit-exact C verification harness for:
 *   1. Atomic single-winner ___release_foreign + acquire ##foreign-released?
 *   2. Lock-free 3-state OpenSSL one-time initialization with error rollback
 *   3. ___os_device_process_fork synchronized PID publish + post-publish poll
 *      and NULL-guarded ___os_device_process_signal / dlerror() fallback
 *   4. Per-device Win32 TTY alt_seq buffer isolation
 *
 * Red-team mutant flags (compile with -DMUT_* to verify CBMC catches each defect):
 *   MUT_NON_ATOMIC_RELEASE   - plain read-then-zero in ___release_foreign
 *   MUT_ZERO_PTR_BEFORE_CAS  - zeroes ptr before claiming release_fn CAS
 *   MUT_OPENSSL_RACE         - plain int check on openssl_initialized
 *   MUT_OPENSSL_NO_ROLLBACK  - leaves openssl_initialized=1 on init error
 *   MUT_FORK_NO_POST_POLL    - omits post-publish WNOHANG poll after fork
 *   MUT_DLERROR_NULL_DEREF   - passes NULL dlerror() straight to string conv
 */

#include <assert.h>
#include <stdint.h>

extern int nondet_int(void);

typedef intptr_t word_t;

/* ---------- 1. Atomic ___release_foreign ---------- */

typedef struct {
  word_t release_fn;
  word_t ptr;
} foreign_obj_t;

static int release_calls = 0;
static int torn_null_calls = 0;

static void invoke_release_fn(word_t ptr) {
  release_calls++;
  if (ptr == 0)
    torn_null_calls++;
}

static void check_foreign_release_interleaving(void) {
  foreign_obj_t f = { 0x1000, 0x2000 };
  release_calls = 0;
  torn_null_calls = 0;

  /* Two concurrent callers interleaved at every memory operation */
  int pc1 = 0, pc2 = 0;
  word_t p1 = 0, p2 = 0;
  word_t fn1 = 0, fn2 = 0;

  for (int step = 0; step < 8; step++) {
    int pick = nondet_int() & 1;
    if (pick == 0) {
      if (pc1 == 0) {
#ifdef MUT_ZERO_PTR_BEFORE_CAS
        p1 = f.ptr;
        f.ptr = 0;
#else
        p1 = f.ptr;
#endif
        pc1 = 1;
      } else if (pc1 == 1) {
#ifdef MUT_NON_ATOMIC_RELEASE
        fn1 = f.release_fn;
        pc1 = (fn1 != 0) ? 2 : 4;
#else
        fn1 = f.release_fn;
        if (fn1 != 0) {
          /* Atomic CAS(f.release_fn, fn1, 0) */
          f.release_fn = 0;
          f.ptr = 0;
          pc1 = 3;
        } else {
          pc1 = 4;
        }
#endif
      } else if (pc1 == 2) {
        f.release_fn = 0;
        f.ptr = 0;
        pc1 = 3;
      } else if (pc1 == 3) {
        invoke_release_fn(p1);
        pc1 = 4;
      }
    } else {
      if (pc2 == 0) {
#ifdef MUT_ZERO_PTR_BEFORE_CAS
        p2 = f.ptr;
        f.ptr = 0;
#else
        p2 = f.ptr;
#endif
        pc2 = 1;
      } else if (pc2 == 1) {
#ifdef MUT_NON_ATOMIC_RELEASE
        fn2 = f.release_fn;
        pc2 = (fn2 != 0) ? 2 : 4;
#else
        fn2 = f.release_fn;
        if (fn2 != 0) {
          f.release_fn = 0;
          f.ptr = 0;
          pc2 = 3;
        } else {
          pc2 = 4;
        }
#endif
      } else if (pc2 == 2) {
        f.release_fn = 0;
        f.ptr = 0;
        pc2 = 3;
      } else if (pc2 == 3) {
        invoke_release_fn(p2);
        pc2 = 4;
      }
    }

    /* ##foreign-released? invariant: if ptr == 0, release_fn must be 0 */
    if (f.ptr == 0)
      assert(f.release_fn == 0);
  }

  assert(release_calls <= 1);
  assert(torn_null_calls == 0);
}

/* ---------- 2. 3-State OpenSSL Once-Init ---------- */

static void check_openssl_once_init(void) {
  word_t state = 0; /* 0=uninit, 1=initing, 2=ready */
  int pc1 = 0, pc2 = 0;
  int active = 0, max_active = 0, inits_done = 0;
  int fail_once = nondet_int() & 1;

  for (int step = 0; step < 6; step++) {
    int pick = nondet_int() & 1;
    if (pick == 0) {
      if (pc1 == 0) {
        if (state == 2) {
          pc1 = 2;
        } else if (state == 0) {
#ifndef MUT_OPENSSL_RACE
          state = 1;
#endif
          active++;
          if (active > max_active) max_active = active;
          pc1 = 1;
        }
      } else if (pc1 == 1) {
        active--;
        if (fail_once) {
          fail_once = 0;
#ifndef MUT_OPENSSL_NO_ROLLBACK
          state = 0;
#endif
          pc1 = 0;
        } else {
          state = 2;
          inits_done++;
          pc1 = 2;
        }
      }
    } else {
      if (pc2 == 0) {
        if (state == 2) {
          pc2 = 2;
        } else if (state == 0) {
#ifndef MUT_OPENSSL_RACE
          state = 1;
#endif
          active++;
          if (active > max_active) max_active = active;
          pc2 = 1;
        }
      } else if (pc2 == 1) {
        active--;
        state = 2;
        inits_done++;
        pc2 = 2;
      }
    }

    assert(max_active <= 1);
    assert(inits_done <= 1);
    if (state == 1 && active == 0)
      assert(0 && "openssl_initialized wedged in state 1 after error");
  }
}

/* ---------- 3. Process-Fork PID Publish + Post-Publish Poll ---------- */

static void check_process_fork_reap(void) {
  int d_pid = 0;
  int child_exited = 1;
  int sigchld_pending = 1;
  int reaped = 0;

  /* Cross-core SIGCHLD arrives and sweeps while d->pid == 0 */
  if (nondet_int() & 1) {
    sigchld_pending = 0;
    if (d_pid > 0 && child_exited)
      reaped = 1;
  }

  /* Parent publishes d->pid under device_process_status_lock */
  d_pid = 1234;

  /* Post-publish WNOHANG poll */
#ifndef MUT_FORK_NO_POST_POLL
  if (d_pid > 0 && child_exited)
    reaped = 1;
#endif

  /* If SIGCHLD already fired and drained, child must not remain a zombie */
  if (child_exited && !sigchld_pending)
    assert(reaped == 1);
}

/* ---------- 4. dlerror() NULL Guard & Per-Device TTY alt_seq ---------- */

typedef struct {
  char *key_seq;
  char alt_seq[3];
} tty_dev_t;

static void check_dlerror_and_tty_alt_seq(void) {
  const char *dl_err = (nondet_int() & 1) ? "symbol not found" : (const char *)0;
  char first_char = 0;
#ifdef MUT_DLERROR_NULL_DEREF
  first_char = dl_err[0];
#else
  if (dl_err != (const char *)0)
    first_char = dl_err[0];
#endif
  (void)first_char;

  tty_dev_t d1 = { 0, { 0, 0, 0 } };
  tty_dev_t d2 = { 0, { 0, 0, 0 } };
  d1.alt_seq[0] = 27; d1.alt_seq[1] = 'a'; d1.alt_seq[2] = '\0';
  d1.key_seq = d1.alt_seq;
  d2.alt_seq[0] = 27; d2.alt_seq[1] = 'z'; d2.alt_seq[2] = '\0';
  d2.key_seq = d2.alt_seq;
  assert(d1.key_seq[1] == 'a');
  assert(d2.key_seq[1] == 'z');
}

int main(void) {
  check_foreign_release_interleaving();
  check_openssl_once_init();
  check_process_fork_reap();
  check_dlerror_and_tty_alt_seq();
  return 0;
}
