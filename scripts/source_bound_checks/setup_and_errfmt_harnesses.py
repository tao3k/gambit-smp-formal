"""Source-bound CBMC harnesses for setup_params release/acquire publication and reentrant error formatting."""
from __future__ import annotations


def build_setup_params_release_acquire_harness(
    get_so_fn: str, set_so_fn: str, get_wl_fn: str, set_wl_fn: str
) -> str:
    return f"""
#include <assert.h>
#include <stddef.h>
#include <stdint.h>

#define ___P(a, b) a
#define ___PVOID (void)
#define ___EXP_FUNC(ret, name) ret name
#define ___CAST(t, x) ((t)(x))
#define ___VOLATILE volatile
typedef uintptr_t ___WORD;
typedef unsigned short *___UCS_2STRING;

static int g_release_stores = 0;
static int g_acquire_loads = 0;
static int g_addref_calls = 0;

static void ___addref_string_list(___UCS_2STRING *p) {{
  if (p != NULL) g_addref_calls++;
}}

static ___WORD ___WORD_LOAD_ACQUIRE(___VOLATILE ___WORD *p) {{
  g_acquire_loads++;
  return *p;
}}

static void ___WORD_STORE_RELEASE(___VOLATILE ___WORD *p, ___WORD v) {{
  g_release_stores++;
  *p = v;
}}

typedef struct {{
  ___UCS_2STRING *module_search_order;
  ___UCS_2STRING *module_whitelist;
}} ___setup_params_t;

typedef struct {{
  ___setup_params_t setup_params;
}} ___gstate_t;

static ___gstate_t g_state_obj;
#define ___GSTATE (&g_state_obj)

{get_so_fn}

{set_so_fn}

{get_wl_fn}

{set_wl_fn}

int main(void) {{
  static unsigned short s1[2] = {{ 'a', 0 }};
  static unsigned short s2[2] = {{ 'b', 0 }};
  static ___UCS_2STRING so_list[2] = {{ s1, NULL }};
  static ___UCS_2STRING wl_list[2] = {{ s2, NULL }};

  ___set_module_search_order(so_list);
  ___set_module_whitelist(wl_list);
  assert(g_addref_calls == 2);
  assert(g_release_stores == 2);

  ___UCS_2STRING *got_so = ___get_module_search_order();
  ___UCS_2STRING *got_wl = ___get_module_whitelist();
  assert(g_acquire_loads == 2);
  assert(got_so == so_list);
  assert(got_wl == wl_list);
  return 0;
}}
"""


def build_error_number_to_string_r_harness(err_num_fn: str) -> str:
    return f"""
#include <assert.h>
#include <stddef.h>
#include <stdint.h>
#include <limits.h>

extern int nondet_int(void);

#define ___P(a, b) a
#define ___HIDDEN static
typedef size_t ___SIZE_T;

{err_num_fn}

int main(void) {{
  /* 1. Small buffer guard must safely null-terminate without out-of-bounds write */
  char tiny[4];
  char *r_tiny = error_number_to_string_r(42, tiny, sizeof(tiny));
  assert(r_tiny == tiny);
  assert(tiny[0] == '\\0');

  /* 2. Reentrant formatting into two independent caller buffers over symbolic codes */
  char buf1[48];
  char buf2[48];
  int c1 = nondet_int();
  int c2 = nondet_int();
  __CPROVER_assume(c1 >= -1000 && c1 <= 1000);
  __CPROVER_assume(c2 >= -1000 && c2 <= 1000);

  char *r1 = error_number_to_string_r(c1, buf1, sizeof(buf1));
  char *r2 = error_number_to_string_r(c2, buf2, sizeof(buf2));

  assert(r1 >= buf1 && r1 < buf1 + sizeof(buf1));
  assert(r2 >= buf2 && r2 < buf2 + sizeof(buf2));
  assert(r1[0] == 'E');
  assert(r2[0] == 'E');

  /* 3. Extreme INT_MIN boundary (no signed negation overflow) */
  char buf3[48];
  char *r3 = error_number_to_string_r(INT_MIN, buf3, sizeof(buf3));
  assert(r3 >= buf3 && r3 < buf3 + sizeof(buf3));
  assert(r3[0] == 'E');
  return 0;
}}
"""


def build_signal_and_fork_reset_harness(
    raise_sig_fn: str, fork_reset_hb_fn: str
) -> str:
    return f"""
#include <assert.h>
#include <stddef.h>
#include <stdint.h>

#define ___P(a, b) a
#define ___PVOID (void)
#define ___FIX(x) ((intptr_t)(x))
#define USE_setitimer 1
#define USE_SIGNALS 1
#define HEARTBEAT_ITIMER 1
#define HEARTBEAT_SIG 26
#define SIG_IGN 1
#define SIG_UNBLOCK 2

typedef intptr_t ___SCMOBJ;
typedef intptr_t ___WORD;

typedef struct {{
  ___WORD intr_flag[6];
  ___WORD intr_enabled;
  ___WORD intr_mask;
  void *stack_trip;
  void *stack_start;
}} ___pstate_struct;
typedef ___pstate_struct *___processor_state;

static int g_emulated_lock_called = 0;
static int g_heartbeat_mut_locked = 0;
static int g_select_aborted = 0;
static int g_setitimer_disarmed = 0;
static int g_sig_ignored = 0;
static int g_sig_unblocked = 0;

struct timeval_stub {{ long tv_sec; long tv_usec; }};
struct itimerval {{ struct timeval_stub it_interval; struct timeval_stub it_value; }};

typedef struct {{
  double current_heartbeat_interval;
  int heartbeat_mut;
}} ___time_mod_t;
static ___time_mod_t ___time_mod = {{ 0.01, 1 }};

/* Instrumented emulated-sync / mutex hooks: signal & fork-child must NEVER invoke them */
#define ___MUTEX_LOCK(m) do {{ g_heartbeat_mut_locked++; }} while (0)
#define ___MUTEX_UNLOCK(m) do {{ }} while (0)
#define ___INTERRUPT_REQ(f) (g_emulated_lock_called++, 1)
#define ___STACK_TRIP_ON() do {{ g_emulated_lock_called++; }} while (0)
#define ___SHARED_MEMORY_BARRIER() do {{ g_emulated_lock_called++; }} while (0)

#define ___SIGNAL_SAFE_WORD_STORE_RELEASE(p, v) do {{ *(p) = (v); }} while (0)
#define ___SIGNAL_SAFE_MEMORY_BARRIER() do {{ }} while (0)
#define ___SIGNAL_SAFE_INTERRUPT_REQ(flags) (1)
#define ___SIGNAL_SAFE_STACK_TRIP_ON() do {{ ___ps->stack_trip = ___ps->stack_start; }} while (0)

static void ___device_select_abort(___processor_state ps) {{
  (void)ps;
  g_select_aborted++;
}}

static int setitimer(int which, const struct itimerval *val, void *old) {{
  (void)which; (void)old;
  if (val->it_interval.tv_sec == 0 && val->it_interval.tv_usec == 0 &&
      val->it_value.tv_sec == 0 && val->it_value.tv_usec == 0)
    g_setitimer_disarmed++;
  return 0;
}}

static void ___set_signal_handler(int sig, int handler) {{
  if (sig == HEARTBEAT_SIG && handler == SIG_IGN) g_sig_ignored++;
}}

static void ___thread_sigmask1(int how, int sig, void *old) {{
  (void)old;
  if (how == SIG_UNBLOCK && sig == HEARTBEAT_SIG) g_sig_unblocked++;
}}

{raise_sig_fn}

{fork_reset_hb_fn}

int main(void) {{
  int dummy_start = 0;
  ___pstate_struct ps = {{ {{0,0,0,0,0,0}}, 0xff, 0, NULL, &dummy_start }};

  ___raise_interrupt_from_signal_pstate(&ps, 0);
  assert(g_emulated_lock_called == 0);
  assert(ps.intr_flag[0] == ___FIX(1));
  assert(ps.stack_trip == &dummy_start);
  assert(g_select_aborted == 1);

  ___reset_heartbeat_interrupt_handling_after_fork();
  assert(g_heartbeat_mut_locked == 0);
  assert(g_setitimer_disarmed == 1);
  assert(g_sig_ignored == 1);
  assert(g_sig_unblocked == 1);
  assert(___time_mod.current_heartbeat_interval == 0.0);
  return 0;
}}
"""
