"""Source-bound CBMC harnesses for OS I/O, device groups, shell environ, process reaping, and TTY signals."""
from __future__ import annotations


def build_select_add_fd_harness(fn_code: str) -> str:
    return f"""
#include <assert.h>
#include <stdint.h>
#include <string.h>

extern int nondet_int(void);

#define ___P(ansi, kr) ansi
#define FOR_READING 0
#define FOR_WRITING 1

typedef struct {{
  struct {{
    struct {{
      int size;
    }} fdset;
  }} os;
}} mock_pstate_io;

static mock_pstate_io g_pstate_io;
#define ___PSTATE (&g_pstate_io)

typedef struct {{
  uint8_t *readfds;
  uint8_t *writefds;
  int highest_fd_plus_1;
}} ___device_select_state;

#define ___FD_SET(fd, bits) ((bits)[(fd) >> 3] |= (uint8_t)(1u << ((fd) & 7)))

/* === VERBATIM FROM lib/os_io.c === */
{fn_code}

int main(void) {{
  uint8_t rbits[16];
  uint8_t wbits[16];
  memset(rbits, 0, sizeof(rbits));
  memset(wbits, 0, sizeof(wbits));
  g_pstate_io.os.fdset.size = 128;

  ___device_select_state st;
  st.readfds = rbits;
  st.writefds = wbits;
  st.highest_fd_plus_1 = 0;

  int fd = nondet_int();
  int op = nondet_int() ? FOR_READING : FOR_WRITING;
  ___device_select_add_fd(&st, fd, op);

  if (fd >= 0 && fd < 128) {{
    uint8_t *target = (op == FOR_READING) ? rbits : wbits;
    assert((target[fd >> 3] & (uint8_t)(1u << (fd & 7))) != 0);
    assert(st.highest_fd_plus_1 == fd + 1);
  }} else {{
    assert(st.highest_fd_plus_1 == 0);
  }}
  return 0;
}}
"""


def build_device_remove_once_harness(fn_code: str) -> str:
    return f"""
#include <assert.h>
#include <stddef.h>
#include <stdint.h>

extern int nondet_int(void);

#define ___HIDDEN static
#define ___P(ansi, kr) ansi
#define ___VOLATILE volatile
typedef int64_t ___WORD;

typedef struct ___device_struct ___device;
typedef struct ___device_group_struct {{
  ___device *list;
  ___VOLATILE ___WORD lock;
}} ___device_group;

struct ___device_struct {{
  ___device_group *group;
  ___device *next;
  ___device *prev;
}};

static int g_lock_held = 0;
static int g_adversary_removed = 0;

static void mock_barrier(void) {{}}
#define ___SHARED_MEMORY_BARRIER() mock_barrier()

static void device_group_lock(___device_group *dg) {{
  assert(g_lock_held == 0);
  g_lock_held = 1;
  /* Adversary may concurrently remove the device before we enter the lock! */
  if (g_adversary_removed && dg->list != 0) {{
    ___device *d = dg->list;
    dg->list = 0;
    d->group = 0;
  }}
}}
static void device_group_unlock(___device_group *dg) {{
  (void)dg;
  assert(g_lock_held == 1);
  g_lock_held = 0;
}}

/* === VERBATIM FROM lib/os_io.c === */
{fn_code}

int main(void) {{
  ___device_group dg;
  ___device dev;
  dg.list = &dev;
  dg.lock = 0;
  dev.group = &dg;
  dev.next = &dev;
  dev.prev = &dev;

  g_adversary_removed = nondet_int() != 0;
  int r1 = device_remove_from_group_once(&dev);
  int r2 = device_remove_from_group_once(&dev);

  assert(g_lock_held == 0);
  assert(dev.group == 0);
  assert(dg.list == 0);
  assert(r2 == 0);
  if (g_adversary_removed) {{
    assert(r1 == 0);
  }} else {{
    assert(r1 == 1);
  }}
  return 0;
}}
"""


def build_shell_environ_lock_harness(lock_fn: str, unlock_fn: str) -> str:
    return f"""
#include <assert.h>
#include <stdint.h>

#define ___HIDDEN static
#define ___PVOID (void)
#define ___VOLATILE volatile
typedef int64_t ___WORD;

typedef struct {{
  ___VOLATILE ___WORD environ_lock;
}} mock_shell_module;

static mock_shell_module ___shell_mod = {{ 0 }};
static int g_barriers = 0;
static int g_cas_calls = 0;
static int g_release_calls = 0;

static ___WORD mock_load_acquire(___VOLATILE ___WORD *p) {{
  return *p;
}}

static ___WORD mock_cas_word(___VOLATILE ___WORD *p, ___WORD expected, ___WORD desired) {{
  g_cas_calls++;
  ___WORD cur = *p;
  if (cur == expected)
    *p = desired;
  return cur;
}}

static void mock_store_release(___VOLATILE ___WORD *p, ___WORD val) {{
  g_release_calls++;
  *p = val;
}}

#define ___WORD_LOAD_ACQUIRE(p) mock_load_acquire((p))
#define ___COMPARE_AND_SWAP_WORD(p, exp, des) mock_cas_word((p), (exp), (des))
#define ___WORD_STORE_RELEASE(p, v) mock_store_release((p), (v))
#define ___SHARED_MEMORY_BARRIER() (g_barriers++)

/* === VERBATIM FROM lib/os_shell.c === */
{lock_fn}

{unlock_fn}

int main(void) {{
  assert(___shell_mod.environ_lock == 0);
  shell_environ_lock();
  assert(___shell_mod.environ_lock == 1);
  assert(g_cas_calls == 1);
  assert(g_barriers >= 1);
  shell_environ_unlock();
  assert(___shell_mod.environ_lock == 0);
  assert(g_release_calls == 1);
  assert(g_barriers >= 2);
  return 0;
}}
"""


def build_os_environ_snapshot_harness(os_environ_fn: str) -> str:
    return f"""
#include <assert.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>

#define USE_environ
#define ___PVOID (void)
#define ___CAST(t, x) ((t)(x))
#define ___FIX(x) (x)
#define ___NO_ERR 0
#define ___HEAP_OVERFLOW_ERR -1
#define ___RETURN_POS 0
#define ___NUL 42
typedef int64_t ___SCMOBJ;
typedef size_t ___SIZE_T;

static char *g_env_items[3] = {{ "A=1", "B=2", 0 }};
static char **environ = g_env_items;
static int g_env_lock_held = 0;
static int g_gc_called_under_lock = 0;
static int g_pstate_dummy = 0;
#define ___PSTATE (&g_pstate_dummy)

static void shell_environ_lock(void) {{
  assert(g_env_lock_held == 0);
  g_env_lock_held = 1;
}}
static void shell_environ_unlock(void) {{
  assert(g_env_lock_held == 1);
  g_env_lock_held = 0;
}}
#define ___ALLOC_MEM(sz) malloc(sz)
#define ___FREE_MEM(p) free(p)

static ___SCMOBJ ___NONNULLCHARSTRINGLIST_to_SCMOBJ(void *ps, char **list, ___SCMOBJ *out, int pos) {{
  (void)ps; (void)pos;
  /* May trigger ___garbage_collect() STW barrier: environ_lock MUST NOT be held! */
  if (g_env_lock_held)
    g_gc_called_under_lock = 1;
  assert(list != 0 && list[0] != 0 && list[0][0] == 'A');
  assert(list[1] != 0 && list[1][0] == 'B');
  assert(list[2] == 0);
  *out = 99;
  return ___FIX(___NO_ERR);
}}
static void ___release_scmobj(___SCMOBJ x) {{ (void)x; }}

/* === VERBATIM FROM lib/os_shell.c === */
{os_environ_fn}

int main(void) {{
  ___SCMOBJ r = ___os_environ();
  assert(r == 99 || r == ___FIX(___HEAP_OVERFLOW_ERR));
  assert(g_env_lock_held == 0);
  assert(g_gc_called_under_lock == 0);
  return 0;
}}
"""


def build_process_poll_and_sigchld_harness(sigchld_fn: str, poll_no_sweep_fn: str, poll_fn: str) -> str:
    return f"""
#include <assert.h>
#include <stdint.h>
#include <stddef.h>

#define USE_POSIX
#define ___HIDDEN static
#define ___P(ansi, kr) ansi
#define ___FIX(x) (x)
#define ___NO_ERR 0
#define WNOHANG 1
#define WIFEXITED(s) (((s) & 0x7f) == 0)
#define WIFSIGNALED(s) (0)
typedef int64_t ___SCMOBJ;
typedef int64_t ___WORD;
typedef int pid_t;
typedef int sig_atomic_t;
#define ___VOLATILE volatile
#define ___SIGNAL_SAFE_WORD_STORE_RELEASE(p, v) (*(p) = (v))
#define ___WORD_LOAD_ACQUIRE(p) (*(p))
#define ___WORD_STORE_RELEASE(p, v) (*(p) = (v))

static int errno = 0;
static ___VOLATILE ___WORD sigchld_pending = 0;
static int g_orphan_sweeps = 0;
static int g_status_lock_held = 0;
static int g_child_exited_unreaped = 1;
static int g_waitpid_any_called = 0;

typedef struct ___device_process_struct {{
  pid_t pid;
  int status;
  int got_status;
}} ___device_process;

static void *___global_device_group(void) {{ return (void*)0; }}
static void device_process_sweep_orphans(void *dg) {{ (void)dg; sigchld_pending = 0; g_orphan_sweeps++; }}
static void device_process_status_lock(___device_process *d) {{ (void)d; assert(g_status_lock_held == 0); g_status_lock_held = 1; }}
static void device_process_status_unlock(___device_process *d) {{ (void)d; assert(g_status_lock_held == 1); g_status_lock_held = 0; }}
static ___SCMOBJ ___device_process_status_set(___device_process *d, int st) {{ d->status = st; d->got_status = 1; return 0; }}

static pid_t ___waitpid_no_EINTR(pid_t pid, int *st, int opts) {{
  (void)opts;
  if (pid == -1) {{
    g_waitpid_any_called = 1;
    g_child_exited_unreaped = 0;
    *st = 0;
    return 42;
  }}
  if (pid == 42 && g_child_exited_unreaped) {{
    g_child_exited_unreaped = 0;
    *st = 0;
    return 42;
  }}
  return 0;
}}

/* === VERBATIM FROM lib/os_io.c === */
{sigchld_fn}

{poll_no_sweep_fn}

{poll_fn}

int main(void) {{
  /* Child 42 exits and SIGCHLD fires BEFORE device registration completes! */
  sigchld_signal_handler(17);
  assert(sigchld_pending == 1);
  assert(g_waitpid_any_called == 0);
  assert(g_child_exited_unreaped == 1);

  /* Spawner now finishes registering pid 42 and polls status */
  ___device_process dev = {{ 42, -1, 0 }};
  ___SCMOBJ e = ___device_process_status_poll(&dev);
  assert(e == 0);
  assert(g_status_lock_held == 0);
  assert(dev.got_status == 1);
  assert(dev.status == 0);
  assert(g_orphan_sweeps == 1);
  return 0;
}}
"""


def build_tty_signal_and_restore_harness(tty_sig_fn: str, restore_locked_fn: str) -> str:
    return f"""
#include <assert.h>
#include <stddef.h>
#include <stdint.h>

#define ___HIDDEN static
#define ___P(ansi, kr) ansi
#define ___BOOL int
#define ___SCMOBJ int64_t
#define ___WORD int64_t
#define ___VOLATILE volatile
#define ___NO_ERR 0
#define ___FIX(x) ((___SCMOBJ)(x))
#define TTY_STAGE_MODE_NOT_SAVED 2
#define TTY_STAGE_MODE_NOT_SET   3

#define SIGINT   2
#define SIGTERM  15
#define SIGWINCH 28
#define SIGCONT  19

typedef struct ___device_tty_struct {{
  struct ___device_tty_struct *mode_save_stack_next;
  int stage;
  int id;
  int updates;
  int gets;
}} ___device_tty;

static int g_user_intr = 0;
static int g_term_intr = 0;
static int g_in_signal_handler = 0;
static int g_signal_called_restore = 0;

static void mock_user_intr(void) {{ g_user_intr++; }}
static void mock_term_intr(void) {{ g_term_intr++; }}

typedef struct {{
  ___device_tty *mode_save_stack;
  void (*user_interrupt_handler)(void);
  void (*terminate_interrupt_handler)(void);
  ___VOLATILE ___WORD sigwinch_epoch;
  ___VOLATILE ___WORD sigcont_epoch;
}} ___tty_module;

static ___tty_module ___tty_mod = {{
  NULL, mock_user_intr, mock_term_intr, 0, 0
}};

#define ___SIGNAL_SAFE_WORD_INC(p) do {{ (*(p))++; }} while (0)

static ___SCMOBJ ___device_tty_mode_get(___device_tty *d) {{
  assert(d != NULL);
  d->gets++;
  return ___FIX(___NO_ERR);
}}

static ___SCMOBJ ___device_tty_mode_update(___device_tty *d, ___BOOL undo) {{
  (void)undo;
  assert(d != NULL);
  d->updates++;
  return ___FIX(___NO_ERR);
}}

/* === VERBATIM FROM lib/os_tty.c === */
{restore_locked_fn}

static ___SCMOBJ ___device_tty_mode_restore(___device_tty *self, ___BOOL remove) {{
  if (g_in_signal_handler) g_signal_called_restore = 1;
  return ___device_tty_mode_restore_locked(self, remove);
}}

{tty_sig_fn}

int main(void) {{
  ___device_tty d1 = {{ NULL, TTY_STAGE_MODE_NOT_SET, 1, 0, 0 }};
  ___device_tty d2 = {{ &d1,  TTY_STAGE_MODE_NOT_SET, 2, 0, 0 }};
  ___device_tty d_absent = {{ NULL, TTY_STAGE_MODE_NOT_SAVED, 3, 0, 0 }};
  ___tty_mod.mode_save_stack = &d2;

  /* 1. Async-signal-safe SIGWINCH and SIGCONT bump monotonic epochs without calling mode_restore */
  g_in_signal_handler = 1;
  tty_signal_handler(SIGWINCH);
  tty_signal_handler(SIGCONT);
  g_in_signal_handler = 0;
  assert(___tty_mod.sigwinch_epoch == 1);
  assert(___tty_mod.sigcont_epoch == 1);
  assert(g_signal_called_restore == 0);
  assert(___tty_mod.mode_save_stack == &d2);
  assert(d2.mode_save_stack_next == &d1);
  assert(d1.mode_save_stack_next == NULL);

  /* 2. Concurrent mode_reset + mode_set: restoring an absent device must NOT NULL-deref and must preserve stack */
  ___SCMOBJ e1 = ___device_tty_mode_restore_locked(&d_absent, 1);
  assert(e1 == ___FIX(___NO_ERR));
  assert(___tty_mod.mode_save_stack == &d2);
  assert(d2.mode_save_stack_next == &d1);
  assert(d1.mode_save_stack_next == NULL);

  /* 3. Removing bottom node d1 leaves d2 cleanly at top */
  ___SCMOBJ e2 = ___device_tty_mode_restore_locked(&d1, 1);
  assert(e2 == ___FIX(___NO_ERR));
  assert(___tty_mod.mode_save_stack == &d2);
  assert(d2.mode_save_stack_next == NULL);

  /* 4. Full reset (NULL, 1) empties stack */
  ___SCMOBJ e3 = ___device_tty_mode_restore_locked(NULL, 1);
  assert(e3 == ___FIX(___NO_ERR));
  assert(___tty_mod.mode_save_stack == NULL);
  return 0;
}}
"""
