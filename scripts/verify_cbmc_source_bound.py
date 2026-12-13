#!/usr/bin/env python3
"""Source-Bound Code-Level CBMC Verifier.

Extracts VERBATIM production C function bodies from a live Gambit source tree
and symbolically verifies them with CBMC under instrumented Gambit runtime
macros, eliminating model-to-code drift:
  1. lib/setup.c :: service_procedural_interrupts_pstate
     - Verifies single-unlock on callback error, node next-link detachment,
       clean empty-queue termination, and red-team double-unlock mutant detection.
  2. lib/mem.c :: gc_hash_table_rehash_exclusive
     - Verifies exclusive REHASHING CAS acquisition, early exit when clean,
       zero concurrent double-rehash, and red-team CAS-bypass mutant detection.
  3. lib/os_io.c :: ___device_select_add_fd (USE_select)
     - Verifies fdset bounds protection over symbolic negative/in-range/OOB fds,
       and red-team unguarded-write mutant detection.
"""

from __future__ import annotations

import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Optional


def extract_c_function(source: str, signature_regex: str) -> str:
    """Extract a complete C function definition starting at signature_regex."""
    m = re.search(signature_regex, source, re.MULTILINE)
    if not m:
        raise ValueError(f"Could not locate C function matching: {signature_regex}")
    start = m.start()
    brace_start = source.find("{", m.end())
    if brace_start == -1:
        raise ValueError(f"Could not find opening brace for: {signature_regex}")

    depth = 0
    i = brace_start
    n = len(source)
    in_str = False
    in_char = False
    in_line_comment = False
    in_block_comment = False
    esc = False

    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""
        if in_line_comment:
            if ch == "\n":
                in_line_comment = False
        elif in_block_comment:
            if ch == "*" and nxt == "/":
                in_block_comment = False
                i += 1
        elif in_str:
            if esc:
                esc = False
            elif ch == "\\":
                esc = True
            elif ch == '"':
                in_str = False
        elif in_char:
            if esc:
                esc = False
            elif ch == "\\":
                esc = True
            elif ch == "'":
                in_char = False
        else:
            if ch == "/" and nxt == "/":
                in_line_comment = True
                i += 1
            elif ch == "/" and nxt == "*":
                in_block_comment = True
                i += 1
            elif ch == '"':
                in_str = True
            elif ch == "'":
                in_char = True
            elif ch == "{":
                depth += 1
            elif ch == "}":
                depth -= 1
                if depth == 0:
                    return source[start : i + 1]
        i += 1

    raise ValueError(f"Unbalanced braces while extracting: {signature_regex}")


def run_cbmc(cbmc_bin: str, c_code: str, extra_flags: list[str], tmp_dir: Path, name: str) -> subprocess.CompletedProcess:
    c_path = tmp_dir / f"{name}.c"
    c_path.write_text(c_code, encoding="utf-8")
    cmd = [cbmc_bin] + extra_flags + [str(c_path)]
    return subprocess.run(cmd, capture_output=True, text=True)


def build_proc_intr_harness(fn_code: str) -> str:
    return f"""
#include <assert.h>
#include <stddef.h>
#include <stdint.h>

extern int nondet_int(void);
extern unsigned int nondet_uint(void);

typedef int ___SCMOBJ;
#define ___HIDDEN static
#define ___P(ansi, kr) ansi
#define ___CAST(t, x) ((t)(x))
#define ___FIX(x) (x)
#define ___NO_ERR 0
#define ___TRU 1
#define ___FAL 0

typedef struct ___procedural_interrupt_header_struct {{
  struct ___procedural_interrupt_header_struct *next;
  ___SCMOBJ (*execute_fn)(void *intr, ___SCMOBJ exec);
}} ___procedural_interrupt_header;

typedef struct {{
  int lock_depth;
  int min_lock_depth;
  ___procedural_interrupt_header *procedural_interrupts_head;
  ___procedural_interrupt_header *procedural_interrupts_tail;
  int procedural_interrupts_mut;
}} mock_pstate;

typedef mock_pstate *___processor_state;
static mock_pstate *g_ps = NULL;

#define ___MUTEX_LOCK(m) do {{ \\
  assert(g_ps->lock_depth == 0); \\
  g_ps->lock_depth++; \\
}} while (0)

#define ___MUTEX_UNLOCK(m) do {{ \\
  g_ps->lock_depth--; \\
  if (g_ps->lock_depth < g_ps->min_lock_depth) g_ps->min_lock_depth = g_ps->lock_depth; \\
  assert(g_ps->lock_depth >= 0); \\
}} while (0)

static int g_exec_count = 0;

static ___SCMOBJ mock_exec(void *intr, ___SCMOBJ exec) {{
  ___procedural_interrupt_header *h = (___procedural_interrupt_header *)intr;
  assert(exec == ___TRU);
  assert(g_ps->lock_depth == 0);
  assert(h->next == NULL);
  g_exec_count++;
  return nondet_int() ? 1 : ___NO_ERR;
}}

/* === VERBATIM FROM lib/setup.c === */
{fn_code}

int main(void) {{
  mock_pstate ps;
  ps.lock_depth = 0;
  ps.min_lock_depth = 0;
  ps.procedural_interrupts_head = NULL;
  ps.procedural_interrupts_tail = NULL;
  ps.procedural_interrupts_mut = 0;
  g_ps = &ps;

  ___procedural_interrupt_header nodes[3];
  unsigned int n = nondet_uint() % 4u;
  for (unsigned int i = 0; i < n; i++) {{
    nodes[i].execute_fn = mock_exec;
    nodes[i].next = (i + 1 < n) ? &nodes[i + 1] : NULL;
  }}
  if (n > 0) {{
    ps.procedural_interrupts_head = &nodes[0];
    ps.procedural_interrupts_tail = &nodes[n - 1];
  }}

  ___SCMOBJ err = service_procedural_interrupts_pstate(&ps);
  assert(ps.lock_depth == 0);
  assert(ps.min_lock_depth == 0);
  if (err == ___FIX(___NO_ERR)) {{
    assert(ps.procedural_interrupts_head == NULL);
    assert(ps.procedural_interrupts_tail == NULL);
    assert(g_exec_count == (int)n);
  }} else {{
    assert(g_exec_count >= 1 && g_exec_count <= (int)n);
  }}
  return 0;
}}
"""


def build_gcht_rehash_harness(fn_code: str, mutate_cas: bool = False) -> str:
    cas_impl = (
        "1 /* MUTANT: bypass CAS */"
        if mutate_cas
        else "(*(ptr) == (oldv) ? (*(ptr) = (newv), 1) : 0)"
    )
    return f"""
#include <assert.h>
#include <stdint.h>

extern int nondet_int(void);
extern unsigned int nondet_uint(void);

typedef intptr_t ___WORD;
typedef ___WORD ___SCMOBJ;

#define ___HIDDEN static
#define ___VOLATILE volatile
#define ___P(ansi, kr) ansi
#define ___CAST(t, x) ((t)(x))
#define ___FIX(x) ((___WORD)(x) << 2)
#define ___FIXAND(a, b) ((a) & (b))
#define ___FIXIOR(a, b) ((a) | (b))
#define ___FIXZEROP(x) ((x) == 0)

#define ___GCHASHTABLE_FLAG_KEY_MOVED 1
#define ___GCHASHTABLE_FLAG_REHASHING 256

static ___WORD g_flags_slot = 0;
static int g_other_rehashing = 0;
static int g_rehash_calls = 0;
static int g_spin_steps = 0;

#define ___GCHASHTABLE_FLAGS_FIELD(ht) g_flags_slot

static ___WORD mock_load_acquire(___VOLATILE ___WORD *p) {{
  return *p;
}}

static void mock_cpu_relax(void) {{
  g_spin_steps++;
  /* Concurrent rehasher completes and clears KEY_MOVED | REHASHING. */
  if (g_other_rehashing) {{
    g_other_rehashing = 0;
    g_flags_slot &= ~___FIX(___GCHASHTABLE_FLAG_KEY_MOVED | ___GCHASHTABLE_FLAG_REHASHING);
  }}
}}

#define ___WORD_LOAD_ACQUIRE(p) mock_load_acquire(p)
#define ___CPU_RELAX() mock_cpu_relax()

static int mock_cas_acquire(___VOLATILE ___WORD *ptr, ___WORD oldv, ___WORD newv) {{
  /* Adversary may steal REHASHING right before CAS. */
  if (!g_other_rehashing && nondet_int()) {{
    g_other_rehashing = 1;
    *ptr |= ___FIX(___GCHASHTABLE_FLAG_REHASHING);
  }}
  return {cas_impl};
}}

#define ___WORD_CAS_ACQUIRE(p, o, n) mock_cas_acquire((p), (o), (n))

static void gc_hash_table_rehash_in_situ(___SCMOBJ ht) {{
  (void)ht;
  assert(g_other_rehashing == 0);
  assert(!___FIXZEROP(___FIXAND(g_flags_slot, ___FIX(___GCHASHTABLE_FLAG_REHASHING))));
  g_rehash_calls++;
  g_flags_slot &= ~___FIX(___GCHASHTABLE_FLAG_KEY_MOVED | ___GCHASHTABLE_FLAG_REHASHING);
}}

/* === VERBATIM FROM lib/mem.c === */
{fn_code}

int main(void) {{
  int key_moved = nondet_int() != 0;
  int other_reh = nondet_int() != 0;
  unsigned int cursors = nondet_uint() % 4u;
  g_other_rehashing = other_reh;
  g_flags_slot = ___FIX((key_moved ? ___GCHASHTABLE_FLAG_KEY_MOVED : 0) |
                        (other_reh ? ___GCHASHTABLE_FLAG_REHASHING : 0) |
                        ((int)cursors * 512));

  gc_hash_table_rehash_exclusive(0);

  /* Must never leave KEY_MOVED or REHASHING set, and must preserve cursor bits. */
  assert(___FIXZEROP(___FIXAND(g_flags_slot, ___FIX(___GCHASHTABLE_FLAG_KEY_MOVED | ___GCHASHTABLE_FLAG_REHASHING))));
  assert(((g_flags_slot >> 2) / 512) == (___WORD)cursors);
  if (!key_moved && !other_reh) {{
    assert(g_rehash_calls == 0);
  }}
  assert(g_rehash_calls <= 1);
  return 0;
}}
"""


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


def build_release_rc_harness(dec_fn: str, free_fn: str, release_fn: str, str_list_fn: str) -> str:
    return f"""
#include <assert.h>
#include <stdint.h>

extern int nondet_int(void);

#define ___EXP_FUNC(ret, name) ret name
#define ___P(ansi, kr) ansi
#define ___CAST(t, x) ((t)(x))
typedef int64_t ___WORD;
typedef int64_t ___SCMOBJ;

typedef struct ___rc_header_struct {{
  struct ___rc_header_struct *prev;
  struct ___rc_header_struct *next;
  ___WORD refcount;
  ___SCMOBJ data;
}} ___rc_header;

static int g_mem_lock_held = 0;
static int g_lock_acquires = 0;
static int g_free_count = 0;
static int g_str_released = 0;

static void mock_global_lock(void) {{
  assert(g_mem_lock_held == 0);
  g_mem_lock_held = 1;
  g_lock_acquires++;
}}
static void mock_global_unlock(void) {{
  assert(g_mem_lock_held == 1);
  g_mem_lock_held = 0;
}}
#define GLOBAL_MEM_LOCK() mock_global_lock()
#define GLOBAL_MEM_UNLOCK() mock_global_unlock()

static ___WORD mock_fetch_add(___WORD *p, ___WORD delta) {{
  ___WORD prev = *p;
  *p = prev + delta;
  return prev;
}}
#define ___FETCH_AND_ADD_WORD(p, d) mock_fetch_add((p), (d))

static void mock_free(void *p) {{
  (void)p;
  assert(g_mem_lock_held == 0);
  g_free_count++;
}}
#define ___FREE_MEM(p) mock_free(p)

static void ___release_string(void *s) {{
  (void)s;
  g_str_released++;
}}

/* === VERBATIM FROM lib/mem.c & lib/c_intf.c === */
{dec_fn}

{free_fn}

{release_fn}

{str_list_fn}

int main(void) {{
  ___rc_header head;
  ___rc_header node;
  head.prev = &node;
  head.next = &node;
  head.refcount = 1;
  head.data = 0;

  node.prev = &head;
  node.next = &head;
  node.refcount = 2;
  node.data = 0;

  /* First release: refcount 2 -> 1 must be 100% lock-free and must not free or unlink! */
  ___release_rc(&node + 1);
  assert(node.refcount == 1);
  assert(g_lock_acquires == 0);
  assert(g_free_count == 0);
  assert(head.next == &node && head.prev == &node);

  /* Second release: refcount 1 -> 0 must acquire lock, unlink, unlock, and free once! */
  ___release_rc(&node + 1);
  assert(node.refcount == 0);
  assert(g_lock_acquires == 1);
  assert(g_mem_lock_held == 0);
  assert(g_free_count == 1);
  assert(head.next == &head && head.prev == &head);

  /* Factored ___release_string_list releases elements ONCE on 1->0 and unlinks/frees ONCE */
  struct {{ ___rc_header h; void *elems[3]; }} sl;
  int dummy_s1 = 1, dummy_s2 = 2;
  sl.h.prev = &head;
  sl.h.next = &head;
  head.prev = &sl.h;
  head.next = &sl.h;
  sl.h.refcount = 2;
  sl.elems[0] = &dummy_s1;
  sl.elems[1] = &dummy_s2;
  sl.elems[2] = 0;

  ___release_string_list(sl.elems);
  assert(sl.h.refcount == 1);
  assert(g_str_released == 0);
  assert(g_free_count == 1);

  ___release_string_list(sl.elems);
  assert(sl.h.refcount == 0);
  assert(g_str_released == 2);
  assert(g_free_count == 2);
  assert(g_mem_lock_held == 0);

  /* NULL pointer must be a clean no-op */
  ___release_rc(0);
  ___release_string_list(0);
  assert(g_free_count == 2);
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


def build_dyn_dl_list_harness(push_fn: str, take_fn: str) -> str:
    return f"""
#include <assert.h>
#include <stddef.h>
#include <stdint.h>

#define ___HIDDEN static
#define ___P(ansi, kr) ansi
#define ___PVOID (void)
#define ___CAST(t, x) ((t)(x))
#define ___VOLATILE volatile
typedef uintptr_t ___WORD;

typedef struct ___dl_entry {{
  struct ___dl_entry *next;
  int descr;
}} ___dl_entry;

typedef struct {{
  ___dl_entry *dl_list;
}} mock_dyn_module;

static mock_dyn_module ___dyn_mod = {{ 0 }};
static int g_cas_inject_contention = 1;
static ___dl_entry g_concurrent_peer;

static ___WORD mock_load_acquire(___VOLATILE ___WORD *p) {{
  return *p;
}}

static ___WORD mock_cas_word(___VOLATILE ___WORD *p, ___WORD expected, ___WORD desired) {{
  /* Simulate a concurrent loader pushing g_concurrent_peer on the first CAS attempt! */
  if (g_cas_inject_contention && desired != 0) {{
    g_cas_inject_contention = 0;
    g_concurrent_peer.next = ___CAST(___dl_entry*, *p);
    *p = ___CAST(___WORD, &g_concurrent_peer);
  }}
  ___WORD cur = *p;
  if (cur == expected)
    *p = desired;
  return cur;
}}

#define ___WORD_LOAD_ACQUIRE(p) mock_load_acquire((p))
#define ___COMPARE_AND_SWAP_WORD(p, exp, des) mock_cas_word((p), (exp), (des))

/* === VERBATIM FROM lib/os_dyn.c === */
{push_fn}

{take_fn}

int main(void) {{
  ___dl_entry e1 = {{ 0, 1 }};
  g_concurrent_peer.next = 0;
  g_concurrent_peer.descr = 2;

  dyn_dl_list_push(&e1);

  ___dl_entry *drained1 = dyn_dl_list_take_all();
  ___dl_entry *drained2 = dyn_dl_list_take_all();
  assert(drained2 == 0);

  /* Both e1 and the concurrently pushed peer MUST be present (zero lost handles). */
  int count = 0;
  int seen1 = 0, seen2 = 0;
  for (___dl_entry *p = drained1; p != 0; p = p->next) {{
    count++;
    if (p == &e1) seen1++;
    if (p == &g_concurrent_peer) seen2++;
  }}
  assert(count == 2);
  assert(seen1 == 1);
  assert(seen2 == 1);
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


def build_multivm_mark_globals_harness(mark_fn: str) -> str:
    return f"""
#include <assert.h>
#include <stdint.h>

#define ___HIDDEN static
#define ___P(ansi, kr) ansi
#define ___PSDNC void *___ps
#define ___PSVNC ___ps
#define ___PSDKR
#define ___PSGET
#define ___PSP ___ps,
typedef int64_t ___SCMOBJ;

typedef struct {{
  struct {{ int gc_glo_count_; }} mem;
  int processor_count;
  ___SCMOBJ glos[8];
}} mock_vms;
typedef mock_vms *___virtual_machine_state;

typedef struct {{
  struct {{
    struct {{ int count; }} glo_list;
  }} mem;
}} mock_gstate;

static mock_vms g_vms;
static mock_gstate g_gstate;
#define ___GSTATE (&g_gstate)
#define ___VMSTATE_FROM_PSTATE(ps) (&g_vms)

static int g_cur_id = 0;
#define ___PROCESSOR_ID(ps, vms) (g_cur_id)

static int g_marked[8];

static void mark_array(void *ps, ___SCMOBJ *arr, int len) {{
  (void)ps;
  int base = (int)(arr - g_vms.glos);
  for (int i = 0; i < len; i++) {{
    assert(base + i >= 0 && base + i < 8);
    g_marked[base + i]++;
  }}
}}

/* === VERBATIM FROM lib/mem.c === */
{mark_fn}

int main(void) {{
  g_vms.processor_count = 2;
  g_gstate.mem.glo_list.count = 5;
  g_vms.mem.gc_glo_count_ = 5;
  for (int i = 0; i < 8; i++) g_marked[i] = 0;

  /* Worker 0 marks its slice */
  g_cur_id = 0;
  mark_global_variables(0);

  /* Peer VM B concurrently allocates a new global (5 -> 6)! */
  g_gstate.mem.glo_list.count = 6;

  /* Worker 1 marks its slice using the synchronized gc_glo_count_ snapshot */
  g_cur_id = 1;
  mark_global_variables(0);

  /* Every pre-existing slot [0, 5) MUST be marked exactly once (slot 2 must NOT be skipped!). */
  for (int i = 0; i < 5; i++)
    assert(g_marked[i] == 1);
  return 0;
}}
"""


def build_process_poll_and_sigchld_harness(sigchld_fn: str, poll_fn: str) -> str:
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
typedef int pid_t;
typedef int sig_atomic_t;

static int errno = 0;
static volatile sig_atomic_t sigchld_pending = 0;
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


def build_cleanup_vm_list_mutex_harness(cleanup_fn: str) -> str:
    return f"""
#include <assert.h>
#include <stddef.h>

#define ___EXP_FUNC(t, name) t name
#define ___PVOID (void)
#define ___FAL 0
#define ___PSP

typedef struct vm_state_s {{
  struct vm_state_s *prev;
  int processor_count;
}} vm_state_t;
typedef vm_state_t *___virtual_machine_state;
typedef void *___processor_state;

typedef struct {{
  int setup_state;
  int vm_list_mut_locked;
  int vm_list_mut_destroyed;
  vm_state_t vmstate0;
}} gstate_t;

static vm_state_t g_vm1;
static gstate_t g_gstate_obj;
static gstate_t *___GSTATE = &g_gstate_obj;
static void *___PSTATE = 0;
static int g_cleaned_vms = 0;

#define vm_list_mut vm_list_mut_locked
#define ___MUTEX_LOCK(m) do {{ assert((m) == 0); (m) = 1; }} while (0)
#define ___MUTEX_UNLOCK(m) do {{ assert((m) == 1); (m) = 0; }} while (0)
#define ___MUTEX_DESTROY(m) do {{ assert((m) == 0); g_gstate_obj.vm_list_mut_destroyed = 1; }} while (0)

static void ___cleanup_all_interrupt_handling(void) {{}}
static void ___current_vm_resize(int x, int n) {{ (void)x; (void)n; }}
static void ___cleanup_pstate(___processor_state ps) {{ (void)ps; }}
static void ___cleanup_vmstate(___virtual_machine_state vms) {{
  (void)vms;
  /* ___cleanup_mem_vmstate requires vm_list_mut held during list unlink */
  assert(g_gstate_obj.vm_list_mut_locked == 1);
  g_cleaned_vms++;
}}
static void cleanup_os_and_mem(void) {{}}

/* === VERBATIM FROM lib/setup.c === */
{cleanup_fn}

int main(void) {{
  g_gstate_obj.setup_state = 1;
  g_gstate_obj.vm_list_mut_locked = 0;
  g_gstate_obj.vm_list_mut_destroyed = 0;
  g_gstate_obj.vmstate0.processor_count = 2;
  g_gstate_obj.vmstate0.prev = &g_vm1;
  g_vm1.processor_count = 1;
  g_vm1.prev = &g_gstate_obj.vmstate0;

  ___cleanup();

  assert(g_cleaned_vms == 2);
  assert(g_gstate_obj.vm_list_mut_locked == 0);
  assert(g_gstate_obj.vm_list_mut_destroyed == 1);
  return 0;
}}
"""


def build_device_cleanup_and_group_drain_harness(cleanup_fn: str, group_cleanup_fn: str) -> str:
    return f"""
#include <assert.h>
#include <stddef.h>

#define ___P(ansi, kr) ansi
#define ___CAST(t, x) ((t)(x))
#define ___FIX(x) (x)
#define ___NO_ERR 0
#define ___UNKNOWN_ERR -1
#define ___ERR_CODE_EAGAIN -2
#define ___DIRECTION_RD 1
#define ___DIRECTION_WR 2
#define ___SINGLE_THREADED_VMS

typedef int ___SCMOBJ;

typedef struct ___device_group_struct ___device_group;
typedef struct ___device_struct {{
  int id;
  ___device_group *group;
  struct ___device_struct *next;
  struct ___device_struct *prev;
}} ___device;

struct ___device_group_struct {{
  ___device *list;
}};

static struct {{ int time_pos_infinity; }} ___time_mod = {{ 0 }};
static int g_rd_closed[2] = {{ 0, 0 }};
static int g_wr_closed[2] = {{ 0, 0 }};
static int g_released[2] = {{ 0, 0 }};
static int g_group_freed = 0;

static void device_group_lock(___device_group *dg) {{ (void)dg; }}
static void device_group_unlock(___device_group *dg) {{ (void)dg; }}

static int device_remove_from_group_once(___device *self) {{
  ___device_group *dg = self->group;
  if (dg == NULL)
    return 0;
  if (self->next == self) {{
    dg->list = NULL;
  }} else {{
    if (dg->list == self)
      dg->list = self->next;
    self->prev->next = self->next;
    self->next->prev = self->prev;
    self->next = self;
    self->prev = self;
  }}
  self->group = NULL;
  return 1;
}}

static ___SCMOBJ ___device_close(___device *self, int dir) {{
  if (dir == ___DIRECTION_RD) {{
    g_rd_closed[self->id] = 1;
    /* Device 0 fails RD close with a non-EAGAIN error (e.g., EBADF/ECONNRESET). */
    return (self->id == 0) ? -9 : ___FIX(___NO_ERR);
  }}
  g_wr_closed[self->id] = 1;
  return ___FIX(___NO_ERR);
}}

static ___SCMOBJ ___device_select(___device **devs, int nrd, int nwr, int flags, int t) {{
  (void)devs; (void)nrd; (void)nwr; (void)flags; (void)t;
  return ___FIX(___NO_ERR);
}}

static ___SCMOBJ ___device_release(___device *self) {{
  g_released[self->id] = 1;
  return ___FIX(___NO_ERR);
}}

#define ___FREE_MEM(p) do {{ (void)(p); g_group_freed = 1; }} while (0)

/* === VERBATIM FROM lib/os_io.c === */
{cleanup_fn}

{group_cleanup_fn}

int main(void) {{
  ___device_group dg;
  ___device d0 = {{ 0, &dg, NULL, NULL }};
  ___device d1 = {{ 1, &dg, NULL, NULL }};
  d0.next = &d1; d0.prev = &d1;
  d1.next = &d0; d1.prev = &d0;
  dg.list = &d0;

  ___device_group_cleanup(&dg);

  assert(g_group_freed == 1);
  assert(dg.list == NULL);
  assert(d0.group == NULL && d1.group == NULL);
  assert(g_rd_closed[0] == 1 && g_wr_closed[0] == 1 && g_released[0] == 1);
  assert(g_rd_closed[1] == 1 && g_wr_closed[1] == 1 && g_released[1] == 1);
  return 0;
}}
"""


def build_os_user_name_leaf_mutex_harness(strdup_fn: str, user_name_fn: str) -> str:
    return f"""
#include <assert.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>

#define ___HIDDEN static
#define ___P(ansi, kr) ansi
#define ___PVOID (void)
#define ___CAST(t, x) ((t)(x))
#define ___FIX(x) (x)
#define ___NO_ERR 0
#define ___CTOS_HEAP_OVERFLOW_ERR -10
#define ___RETURN_POS 0
#define ___PSTATE ((void*)0)
#define ___CE(x) 0
#define USE_getpwnam

typedef int ___SCMOBJ;
typedef size_t ___SIZE_T;

static int g_user_mut_locked = 0;
static int g_alloc_count = 0;
static int g_free_count = 0;

struct {{ int user_info_mut; }} os_db_locks = {{ 0 }};

#define ___MUTEX_LOCK(m) do {{ (void)(m); assert(g_user_mut_locked == 0); g_user_mut_locked = 1; }} while (0)
#define ___MUTEX_UNLOCK(m) do {{ (void)(m); assert(g_user_mut_locked == 1); g_user_mut_locked = 0; }} while (0)

static void *mock_alloc(size_t n) {{
  void *p = malloc(n);
  if (p != NULL)
    g_alloc_count++;
  return p;
}}
static void mock_free(void *p) {{
  g_free_count++;
  free(p);
}}
#define ___ALLOC_MEM(n) mock_alloc((n))
#define ___FREE_MEM(p) mock_free((p))

struct passwd {{ const char *pw_name; }};
static struct passwd g_static_pw = {{ "gambit" }};
static int geteuid(void) {{ return 1000; }}
static struct passwd *getpwuid(int uid) {{ (void)uid; return &g_static_pw; }}
static ___SCMOBJ err_code_from_errno(void) {{ return -1; }}
static void ___release_scmobj(___SCMOBJ x) {{ (void)x; }}

/* GC-capable Scheme allocation: MUST NEVER be called while user_info_mut is held! */
static ___SCMOBJ ___NONNULLSTRING_to_SCMOBJ(void *ps, const char *s, ___SCMOBJ *out, int pos, int ce) {{
  (void)ps; (void)pos; (void)ce;
  assert(g_user_mut_locked == 0);
  assert(s != NULL && s[0] == 'g');
  *out = 42;
  return ___FIX(___NO_ERR);
}}

/* === VERBATIM FROM lib/os_setup.c === */
{strdup_fn}

{user_name_fn}

int main(void) {{
  ___SCMOBJ r = ___os_user_name();
  assert(r == 42 || r == ___FIX(___CTOS_HEAP_OVERFLOW_ERR+___RETURN_POS));
  assert(g_user_mut_locked == 0);
  assert(g_alloc_count == g_free_count);
  return 0;
}}
"""


def build_vm_resize_rollback_harness(resize_fn: str) -> str:
    return f"""
#include <assert.h>
#include <stddef.h>

#define ___P(ansi, kr) ansi
#define ___CAST(t, x) ((t)(x))
#define ___FIX(x) (x)
#define ___NO_ERR 0
#define ___HEAP_OVERFLOW_ERR -2
#define ___MIN_NB_MSECTIONS_PER_PROCESSOR 1
#define ___PSP
#define OP_SET_PROCESSOR_COUNT 1
#define BARRIER() do {{}} while (0)

typedef int ___SCMOBJ;
typedef int ___WORD;

typedef struct {{ void (*start_fn)(void); void *data_ptr; ___SCMOBJ data_scmobj; }} ___thread;
typedef struct {{ int id; ___thread os_thread; }} ___processor_state_struct;
typedef ___processor_state_struct *___processor_state;

typedef struct {{
  int processor_count;
  struct {{
    int target_processor_count_;
    struct {{ int nb_sections; }} *the_msections_;
    int nb_msections_assigned_;
  }} mem;
  ___processor_state_struct pstates[6];
}} ___virtual_machine_state_struct;
typedef ___virtual_machine_state_struct *___virtual_machine_state;

typedef struct {{ int op; ___WORD arg[2]; }} ___sync_op_struct;

static ___virtual_machine_state_struct g_vm;
static struct {{ int nb_sections; }} g_msections = {{ 100 }};
static int g_setup_called[6] = {{ 0, 0, 0, 0, 0, 0 }};
static int g_cleanup_called[6] = {{ 0, 0, 0, 0, 0, 0 }};

#define ___VMSTATE_FROM_PSTATE(ps) (&g_vm)
#define ___PROCESSOR_ID(ps, vms) ((ps)->id)
#define ___PSTATE_FROM_PROCESSOR_ID(i, vms) (&(vms)->pstates[(i)])

static int ___garbage_collect_pstate(___processor_state ps, int w) {{ (void)ps; (void)w; return 0; }}
static int barrier_sync_op(___sync_op_struct *sop) {{ (void)sop; return 0; }}
static void ___thread_exit(void) {{}}
static void ___thread_join(___thread *t) {{ (void)t; }}
static ___SCMOBJ ___thread_create(___thread *t) {{ (void)t; return ___FIX(___NO_ERR); }}
static void ___fatal_error(char **msgs) {{ (void)msgs; }}
static void start_processor_execution(void) {{}}

static ___SCMOBJ ___setup_pstate(___processor_state ps, ___virtual_machine_state vms) {{
  (void)vms;
  g_setup_called[ps->id]++;
  /* Fail on processor 4 after processors 2 and 3 succeeded. */
  if (ps->id == 4)
    return ___FIX(___HEAP_OVERFLOW_ERR);
  return ___FIX(___NO_ERR);
}}

static void ___cleanup_pstate(___processor_state ps) {{
  g_cleanup_called[ps->id]++;
}}

/* === VERBATIM FROM lib/setup.c === */
{resize_fn}

int main(void) {{
  for (int i = 0; i < 6; i++)
    g_vm.pstates[i].id = i;
  g_vm.processor_count = 2;
  g_vm.mem.the_msections_ = &g_msections;
  g_vm.mem.nb_msections_assigned_ = 2;

  ___SCMOBJ err = ___vm_resize_pstate(&g_vm.pstates[0], 0, 5);
  assert(err == ___FIX(___HEAP_OVERFLOW_ERR));
  /* Processors 2 and 3 succeeded and must each be cleaned up exactly once. */
  assert(g_cleanup_called[2] == 1);
  assert(g_cleanup_called[3] == 1);
  /* Failed processor 4 must NOT be cleaned up (nor double-cleaned). */
  assert(g_cleanup_called[4] == 0);
  /* target_processor_count_ must be restored to initial (2) on growth failure. */
  assert(g_vm.mem.target_processor_count_ == 2);
  return 0;
}}
"""


def build_pstate_sync_and_intr_lifecycle_harness(
    cleanup_intr_fn: str,
    cleanup_sync_fn: str,
    cleanup_pstate_fn: str,
) -> str:
    return f"""
#include <assert.h>
#include <stddef.h>

#define ___HIDDEN static
#define ___EXP_FUNC(t, name) t name
#define ___P(ansi, kr) ansi
#define ___CAST(t, x) ((t)(x))

typedef struct ___proc_intr_hdr {{
  struct ___proc_intr_hdr *next;
}} ___procedural_interrupt_header;

typedef struct {{
  int intr_mut_locked;
  int intr_mut_destroyed;
  int sync_mut_locked;
  int sync_mut_acquired_before_destroy;
  int sync_mut_destroyed;
  int sync_cv_destroyed;
  int os_mem_cleaned;
  ___procedural_interrupt_header *procedural_interrupts_head;
  ___procedural_interrupt_header *procedural_interrupts_tail;
}} pstate_t;

typedef pstate_t *___processor_state;

#define procedural_interrupts_mut intr_mut_locked
#define sync_mut sync_mut_locked
#define sync_cv sync_cv_destroyed

#define ___MUTEX_LOCK(m) do {{ \\
  assert((m) == 0); \\
  (m) = 1; \\
  if (&(m) == &g_ps.sync_mut_locked) g_ps.sync_mut_acquired_before_destroy = 1; \\
}} while (0)
#define ___MUTEX_UNLOCK(m) do {{ assert((m) == 1); (m) = 0; }} while (0)
#define ___MUTEX_DESTROY(m) do {{ \\
  assert((m) == 0); \\
  if (&(m) == &g_ps.intr_mut_locked) g_ps.intr_mut_destroyed = 1; \\
  if (&(m) == &g_ps.sync_mut_locked) {{ \\
    assert(g_ps.sync_mut_acquired_before_destroy == 1); \\
    assert(g_ps.sync_cv_destroyed == 1); \\
    g_ps.sync_mut_destroyed = 1; \\
  }} \\
}} while (0)
#define ___CONDVAR_DESTROY(cv) do {{ \\
  assert(g_ps.sync_mut_acquired_before_destroy == 1); \\
  assert(g_ps.sync_mut_locked == 0); \\
  (cv) = 1; \\
}} while (0)

static pstate_t g_ps;
static int g_released_intrs = 0;
static void release_procedural_interrupt(void *p) {{ (void)p; g_released_intrs++; }}
static void cleanup_os_and_mem_pstate(___processor_state ps) {{ ps->os_mem_cleaned = 1; }}

/* === VERBATIM FROM lib/setup.c === */
{cleanup_intr_fn}
{cleanup_sync_fn}
{cleanup_pstate_fn}

int main(void) {{
  ___procedural_interrupt_header h1 = {{ NULL }};
  g_ps.intr_mut_locked = 0;
  g_ps.intr_mut_destroyed = 0;
  g_ps.sync_mut_locked = 0;
  g_ps.sync_mut_acquired_before_destroy = 0;
  g_ps.sync_mut_destroyed = 0;
  g_ps.sync_cv_destroyed = 0;
  g_ps.os_mem_cleaned = 0;
  g_ps.procedural_interrupts_head = &h1;
  g_ps.procedural_interrupts_tail = &h1;

  ___cleanup_pstate(&g_ps);

  assert(g_released_intrs == 1);
  assert(g_ps.procedural_interrupts_head == NULL);
  assert(g_ps.procedural_interrupts_tail == NULL);
  assert(g_ps.intr_mut_locked == 0);
  assert(g_ps.intr_mut_destroyed == 1);
  assert(g_ps.sync_mut_acquired_before_destroy == 1);
  assert(g_ps.sync_cv_destroyed == 1);
  assert(g_ps.sync_mut_destroyed == 1);
  assert(g_ps.os_mem_cleaned == 1);
  return 0;
}}
"""


def verify_source_tree(gambit_src: Path, cbmc_bin: str) -> int:
    setup_c = (gambit_src / "lib" / "setup.c").read_text(encoding="utf-8", errors="replace")
    mem_c = (gambit_src / "lib" / "mem.c").read_text(encoding="utf-8", errors="replace")
    c_intf_c = (gambit_src / "lib" / "c_intf.c").read_text(encoding="utf-8", errors="replace")
    os_io_c = (gambit_src / "lib" / "os_io.c").read_text(encoding="utf-8", errors="replace")
    os_dyn_c = (gambit_src / "lib" / "os_dyn.c").read_text(encoding="utf-8", errors="replace")
    os_shell_c = (gambit_src / "lib" / "os_shell.c").read_text(encoding="utf-8", errors="replace")
    os_tty_c = (gambit_src / "lib" / "os_tty.c").read_text(encoding="utf-8", errors="replace")
    os_setup_c = (gambit_src / "lib" / "os_setup.c").read_text(encoding="utf-8", errors="replace")

    proc_intr_fn = extract_c_function(setup_c, r"^___HIDDEN\s+___SCMOBJ\s+service_procedural_interrupts_pstate\b")
    gcht_rehash_fn = extract_c_function(mem_c, r"^___HIDDEN\s+void\s+gc_hash_table_rehash_exclusive\b")
    select_add_fn = extract_c_function(os_io_c, r"^void\s+___device_select_add_fd\b")
    release_rc_dec_fn = extract_c_function(mem_c, r"^int\s+___release_rc_dec\b")
    release_rc_free_fn = extract_c_function(mem_c, r"^void\s+___release_rc_free\b")
    release_rc_fn = extract_c_function(mem_c, r"^___EXP_FUNC\(void,___release_rc\)")
    release_str_list_fn = extract_c_function(c_intf_c, r"^___EXP_FUNC\(void,___release_string_list\)")
    dev_rem_once_fn = extract_c_function(os_io_c, r"^___HIDDEN\s+int\s+device_remove_from_group_once\b")
    dyn_push_fn = extract_c_function(os_dyn_c, r"^___HIDDEN\s+void\s+dyn_dl_list_push\b")
    dyn_take_fn = extract_c_function(os_dyn_c, r"^___HIDDEN\s+___dl_entry\s+\*dyn_dl_list_take_all\b")
    shell_lock_fn = extract_c_function(os_shell_c, r"^___HIDDEN\s+void\s+shell_environ_lock\b")
    shell_unlock_fn = extract_c_function(os_shell_c, r"^___HIDDEN\s+void\s+shell_environ_unlock\b")
    os_environ_fn = extract_c_function(os_shell_c, r"^___SCMOBJ\s+___os_environ\b")
    mark_globals_fn = extract_c_function(mem_c, r"^___HIDDEN\s+void\s+mark_global_variables\b")
    sigchld_fn = extract_c_function(os_io_c, r"^___HIDDEN\s+void\s+sigchld_signal_handler\b")
    proc_poll_fn = extract_c_function(os_io_c, r"^___SCMOBJ\s+___device_process_status_poll\b")
    tty_sig_fn = extract_c_function(os_tty_c, r"^void\s+tty_signal_handler\b")
    tty_restore_fn = extract_c_function(os_tty_c, r"^___HIDDEN\s+___SCMOBJ\s+___device_tty_mode_restore_locked\b")
    cleanup_fn = extract_c_function(setup_c, r"^___EXP_FUNC\(void,___cleanup\)")
    dev_cleanup_fn = extract_c_function(os_io_c, r"^___SCMOBJ\s+___device_cleanup\b")
    dev_grp_cleanup_fn = extract_c_function(os_io_c, r"^void\s+___device_group_cleanup\b")
    os_db_strdup_fn = extract_c_function(os_setup_c, r"^___HIDDEN\s+___SCMOBJ\s+os_db_strdup\b")
    os_user_name_fn = extract_c_function(os_setup_c, r"^___SCMOBJ\s+___os_user_name\b")
    vm_resize_fn = extract_c_function(setup_c, r"^___SCMOBJ\s+___vm_resize_pstate\b")
    cleanup_intr_fn = extract_c_function(setup_c, r"^___HIDDEN\s+void\s+cleanup_interrupts_pstate\b")
    cleanup_sync_fn = extract_c_function(setup_c, r"^___HIDDEN\s+void\s+cleanup_sync_op_pstate\b")
    cleanup_pstate_fn = extract_c_function(setup_c, r"^___EXP_FUNC\(void,___cleanup_pstate\)")

    # Also statically verify SYNC_SEND_MSG holds sync_mut across ___WORD_STORE_RELEASE and ___CONDVAR_SIGNAL,
    # and SYNC_GET_MSG uses ___WORD_LOAD_ACQUIRE.
    send_m = re.search(r"#define\s+SYNC_SEND_MSG\b.*?(?:\n(?![ \t]*\\|\s*do\b|\s*\{|\s*___|\s*\(|\s*\}).*?)", setup_c, re.S)
    send_idx = setup_c.find("#define SYNC_SEND_MSG(")
    send_end = setup_c.find("while (0)", send_idx if send_idx >= 0 else 0)
    send_block = setup_c[send_idx:send_end] if (send_idx >= 0 and send_end > send_idx) else ""
    p_lock = send_block.find("___MUTEX_LOCK")
    p_rel = send_block.find("___WORD_STORE_RELEASE")
    p_sig = send_block.find("___CONDVAR_SIGNAL")
    p_unlock = send_block.find("___MUTEX_UNLOCK")
    if not (0 <= p_lock < p_rel < p_sig < p_unlock):
        print("FAIL: SYNC_SEND_MSG does not order MUTEX_LOCK < WORD_STORE_RELEASE < CONDVAR_SIGNAL < MUTEX_UNLOCK!", file=sys.stderr)
        return 1
    get_idx = setup_c.find("#define SYNC_GET_MSG(")
    get_end = setup_c.find("while (0)", get_idx if get_idx >= 0 else 0)
    get_block = setup_c[get_idx:get_end] if (get_idx >= 0 and get_end > get_idx) else ""
    if "___WORD_LOAD_ACQUIRE" not in get_block:
        print("FAIL: SYNC_GET_MSG does not use ___WORD_LOAD_ACQUIRE!", file=sys.stderr)
        return 1

    # Also statically verify ack-before-drain order in ___service_interrupts_pstate
    svc_intr_fn = extract_c_function(setup_c, r"^___EXP_FUNC\(___SCMOBJ,___service_interrupts_pstate\)")
    pos_clear = svc_intr_fn.find("___INTR_OTHER")
    pos_barrier = svc_intr_fn.find("___SHARED_MEMORY_BARRIER()", pos_clear if pos_clear >= 0 else 0)
    pos_drain = svc_intr_fn.find("service_procedural_interrupts_pstate", pos_barrier if pos_barrier >= 0 else 0)
    if not (0 <= pos_clear < pos_barrier < pos_drain):
        print("FAIL: ___service_interrupts_pstate does not clear INTR_OTHER + barrier before drain!", file=sys.stderr)
        return 1

    base_flags = [
        "--signed-overflow-check",
        "--pointer-check",
        "--bounds-check",
        "--pointer-overflow-check",
        "--unwinding-assertions",
        "--unwind",
        "10",
    ]

    with tempfile.TemporaryDirectory(prefix="cbmc_src_bound_") as tmp:
        tmp_dir = Path(tmp)

        checks = [
            ("service_procedural_interrupts_pstate", build_proc_intr_harness(proc_intr_fn), base_flags),
            ("gc_hash_table_rehash_exclusive", build_gcht_rehash_harness(gcht_rehash_fn, mutate_cas=False), base_flags),
            ("___device_select_add_fd", build_select_add_fd_harness(select_add_fn), base_flags),
            ("___release_rc_and_string_list", build_release_rc_harness(release_rc_dec_fn, release_rc_free_fn, release_rc_fn, release_str_list_fn), base_flags),
            ("device_remove_from_group_once", build_device_remove_once_harness(dev_rem_once_fn), base_flags),
            ("dyn_dl_list_push_and_take_all", build_dyn_dl_list_harness(dyn_push_fn, dyn_take_fn), base_flags),
            ("shell_environ_lock_and_unlock", build_shell_environ_lock_harness(shell_lock_fn, shell_unlock_fn), base_flags),
            ("___os_environ_gc_safe_snapshot", build_os_environ_snapshot_harness(os_environ_fn), base_flags),
            ("mark_global_variables_multivm_snapshot", build_multivm_mark_globals_harness(mark_globals_fn), base_flags),
            ("sigchld_and_process_status_poll", build_process_poll_and_sigchld_harness(sigchld_fn, proc_poll_fn), base_flags),
            ("tty_signal_handler_and_mode_restore_locked", build_tty_signal_and_restore_harness(tty_sig_fn, tty_restore_fn), base_flags),
            ("cleanup_vm_list_mut_unlock_before_destroy", build_cleanup_vm_list_mutex_harness(cleanup_fn), base_flags),
            ("device_cleanup_and_group_drain", build_device_cleanup_and_group_drain_harness(dev_cleanup_fn, dev_grp_cleanup_fn), base_flags),
            ("os_user_name_leaf_mutex_before_gc", build_os_user_name_leaf_mutex_harness(os_db_strdup_fn, os_user_name_fn), base_flags),
            ("vm_resize_pstate_rollback_prefix", build_vm_resize_rollback_harness(vm_resize_fn), base_flags),
            ("pstate_sync_and_intr_cleanup_lifecycle", build_pstate_sync_and_intr_lifecycle_harness(cleanup_intr_fn, cleanup_sync_fn, cleanup_pstate_fn), base_flags),
        ]

        for label, harness, flags in checks:
            res = run_cbmc(cbmc_bin, harness, flags, tmp_dir, f"pos_{label}")
            if res.returncode != 0:
                print(f"FAIL [POS]: source-bound CBMC failed for {label}:\n{res.stdout}\n{res.stderr}", file=sys.stderr)
                return 1
            print(f"PASS [POS]: source-bound CBMC verified verbatim {label}")

        # Red-team mutants directly against the verbatim extracted production C code
        mut_proc = proc_intr_fn.replace("return err;", "break;", 1)
        if mut_proc == proc_intr_fn:
            print("FAIL: could not construct double-unlock mutant on service_procedural_interrupts_pstate", file=sys.stderr)
            return 1

        mut_select = re.sub(
            r"if\s*\(fd\s*<\s*0\s*\|\|\s*fd\s*>=\s*___PSTATE->os\.fdset\.size\)\s*return;",
            "/* MUTANT: bounds guard removed */",
            select_add_fn,
            count=1,
        )
        if mut_select == select_add_fn:
            print("FAIL: could not construct OOB mutant on ___device_select_add_fd", file=sys.stderr)
            return 1

        mut_release_rc_free = release_rc_free_fn.replace("GLOBAL_MEM_LOCK();", "/* MUTANT: lock removed */", 1)
        if mut_release_rc_free == release_rc_free_fn:
            print("FAIL: could not construct unlocked-unlink mutant on ___release_rc_free", file=sys.stderr)
            return 1

        mut_dev_rem = dev_rem_once_fn.replace("if (dev->group != dgroup)", "if (0)", 1)
        if mut_dev_rem == dev_rem_once_fn:
            print("FAIL: could not construct double-remove mutant on device_remove_from_group_once", file=sys.stderr)
            return 1

        mut_dyn_push = dyn_push_fn.replace(
            "!= ___CAST(___WORD, head));",
            "== ___CAST(___WORD, head) && 0); ___dyn_mod.dl_list = p;",
            1,
        )
        if mut_dyn_push == dyn_push_fn:
            print("FAIL: could not construct non-atomic push mutant on dyn_dl_list_push", file=sys.stderr)
            return 1

        mut_shell_unlock = shell_unlock_fn.replace("___SHARED_MEMORY_BARRIER();", "/* MUTANT: barrier removed */", 1)
        if mut_shell_unlock == shell_unlock_fn:
            print("FAIL: could not construct missing-barrier mutant on shell_environ_unlock", file=sys.stderr)
            return 1

        mut_os_env = os_environ_fn.replace("shell_environ_unlock ();", "/* MUTANT: lock held across SCMOBJ alloc */", 1)
        if mut_os_env == os_environ_fn:
            print("FAIL: could not construct GC-under-lock mutant on ___os_environ", file=sys.stderr)
            return 1

        mut_mark_glo = mark_globals_fn.replace("___vms->mem.gc_glo_count_", "___GSTATE->mem.glo_list.count", 1)
        if mut_mark_glo == mark_globals_fn:
            print("FAIL: could not construct live-count mutant on mark_global_variables", file=sys.stderr)
            return 1

        mut_sigchld = sigchld_fn.replace(
            "sigchld_pending = 1;",
            "{ int _st; ___waitpid_no_EINTR(-1, &_st, WNOHANG); sigchld_pending = 1; }",
            1,
        )
        if mut_sigchld == sigchld_fn:
            print("FAIL: could not construct waitpid(-1) mutant on sigchld_signal_handler", file=sys.stderr)
            return 1

        mut_tty_restore_null = tty_restore_fn.replace("while (curr != NULL && curr != d)", "while (curr != d)", 1)
        if mut_tty_restore_null == tty_restore_fn:
            print("FAIL: could not construct missing-NULL-guard mutant on ___device_tty_mode_restore_locked", file=sys.stderr)
            return 1

        mut_tty_sigcont = tty_sig_fn.replace(
            "___SIGNAL_SAFE_WORD_INC (&___tty_mod.sigcont_epoch);",
            "___device_tty_mode_restore (NULL, 0);",
            1,
        )
        if mut_tty_sigcont == tty_sig_fn:
            print("FAIL: could not construct direct-restore mutant on tty_signal_handler", file=sys.stderr)
            return 1

        mut_cleanup_locked_destroy = cleanup_fn.replace(
            "___MUTEX_UNLOCK(___GSTATE->vm_list_mut);",
            "/* MUTANT: unlock removed before destroy */",
            1,
        )
        if mut_cleanup_locked_destroy == cleanup_fn:
            print("FAIL: could not construct locked-destroy mutant on ___cleanup", file=sys.stderr)
            return 1

        mut_dev_cleanup_leak = dev_cleanup_fn.replace(
            "if (first_err == ___FIX(___NO_ERR))\n            first_err = e;\n          break;",
            "return e;",
            1,
        )
        if mut_dev_cleanup_leak == dev_cleanup_fn:
            print("FAIL: could not construct early-return leak mutant on ___device_cleanup", file=sys.stderr)
            return 1

        mut_os_uname_gc = os_user_name_fn.replace(
            "___MUTEX_UNLOCK(os_db_locks.user_info_mut);",
            "/* MUTANT: user_info_mut held across ___NONNULLSTRING_to_SCMOBJ */",
            1,
        )
        if mut_os_uname_gc == os_user_name_fn:
            print("FAIL: could not construct lock-across-GC mutant on ___os_user_name", file=sys.stderr)
            return 1

        mut_vm_resize_stale = vm_resize_fn.replace(
            "___cleanup_pstate (___PSTATE_FROM_PROCESSOR_ID(i,___vms));",
            "___cleanup_pstate (ps);",
            1,
        )
        if mut_vm_resize_stale == vm_resize_fn:
            print("FAIL: could not construct stale-ps rollback mutant on ___vm_resize_pstate", file=sys.stderr)
            return 1

        mut_vm_resize_target = vm_resize_fn.replace(
            "___vms->mem.target_processor_count_ = initial;\n\n              BARRIER();",
            "/* MUTANT: target_processor_count_ left stale */\n\n              BARRIER();",
            1,
        )
        if mut_vm_resize_target == vm_resize_fn:
            print("FAIL: could not construct stale-target mutant on ___vm_resize_pstate", file=sys.stderr)
            return 1

        mut_cleanup_sync_nolock = cleanup_sync_fn.replace(
            "___MUTEX_LOCK(___ps->sync_mut);\n  ___MUTEX_UNLOCK(___ps->sync_mut);",
            "/* MUTANT: destroy sync_cv/sync_mut without synchronizing on sync_mut */",
            1,
        )
        if mut_cleanup_sync_nolock == cleanup_sync_fn:
            print("FAIL: could not construct unsynchronized-destroy mutant on cleanup_sync_op_pstate", file=sys.stderr)
            return 1

        mut_cleanup_intr_nodestroy = cleanup_intr_fn.replace(
            "___MUTEX_DESTROY(___ps->procedural_interrupts_mut);",
            "/* MUTANT: leak procedural_interrupts_mut */",
            1,
        )
        if mut_cleanup_intr_nodestroy == cleanup_intr_fn:
            print("FAIL: could not construct leaked-intr-mut mutant on cleanup_interrupts_pstate", file=sys.stderr)
            return 1

        mutants = [
            ("src_proc_intr_double_unlock", build_proc_intr_harness(mut_proc), base_flags),
            ("src_gcht_cas_bypass", build_gcht_rehash_harness(gcht_rehash_fn, mutate_cas=True), base_flags),
            ("src_select_add_fd_oob", build_select_add_fd_harness(mut_select), base_flags),
            ("src_release_rc_unlocked_unlink", build_release_rc_harness(release_rc_dec_fn, mut_release_rc_free, release_rc_fn, release_str_list_fn), base_flags),
            ("src_device_group_double_remove", build_device_remove_once_harness(mut_dev_rem), base_flags),
            ("src_dyn_dl_list_nonatomic_push", build_dyn_dl_list_harness(mut_dyn_push, dyn_take_fn), base_flags),
            ("src_shell_environ_missing_barrier", build_shell_environ_lock_harness(shell_lock_fn, mut_shell_unlock), base_flags),
            ("src_os_environ_lock_across_gc", build_os_environ_snapshot_harness(mut_os_env), base_flags),
            ("src_multivm_mark_globals_live_count", build_multivm_mark_globals_harness(mut_mark_glo), base_flags),
            ("src_sigchld_waitpid_any_steal", build_process_poll_and_sigchld_harness(mut_sigchld, proc_poll_fn), base_flags),
            ("src_tty_restore_missing_null_guard", build_tty_signal_and_restore_harness(tty_sig_fn, mut_tty_restore_null), base_flags),
            ("src_tty_sigcont_direct_restore", build_tty_signal_and_restore_harness(mut_tty_sigcont, tty_restore_fn), base_flags),
            ("src_vm_list_destroy_while_locked", build_cleanup_vm_list_mutex_harness(mut_cleanup_locked_destroy), base_flags),
            ("src_device_cleanup_early_return_leak", build_device_cleanup_and_group_drain_harness(mut_dev_cleanup_leak, dev_grp_cleanup_fn), base_flags),
            ("src_os_user_name_lock_across_gc", build_os_user_name_leaf_mutex_harness(os_db_strdup_fn, mut_os_uname_gc), base_flags),
            ("src_vm_resize_rollback_stale_ps", build_vm_resize_rollback_harness(mut_vm_resize_stale), base_flags),
            ("src_vm_resize_target_not_restored", build_vm_resize_rollback_harness(mut_vm_resize_target), base_flags),
            ("src_cleanup_sync_destroy_without_lock", build_pstate_sync_and_intr_lifecycle_harness(cleanup_intr_fn, mut_cleanup_sync_nolock, cleanup_pstate_fn), base_flags),
            ("src_cleanup_intr_mut_leaked", build_pstate_sync_and_intr_lifecycle_harness(mut_cleanup_intr_nodestroy, cleanup_sync_fn, cleanup_pstate_fn), base_flags),
        ]

        for label, harness, flags in mutants:
            res = run_cbmc(cbmc_bin, harness, flags, tmp_dir, f"neg_{label}")
            if res.returncode == 0:
                print(f"FAIL: source-bound red-team mutant '{label}' escaped!", file=sys.stderr)
                return 1
            print(f"PASS [NEG-CAUGHT]: source-bound CBMC caught {label}")

    print("PASS [SOURCE-BOUND-CBMC]: 16/16 verbatim production C functions verified + 19/19 mutants caught.")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify verbatim Gambit C functions with CBMC.")
    parser.add_argument("--gambit-src", type=Path, required=True, help="Path to Gambit source tree")
    parser.add_argument("--cbmc", default=os.environ.get("CBMC", "cbmc"), help="CBMC binary")
    args = parser.parse_args()

    if not shutil.which(args.cbmc):
        print(f"ERROR: CBMC binary '{args.cbmc}' not found in PATH", file=sys.stderr)
        return 1

    return verify_source_tree(args.gambit_src, args.cbmc)


if __name__ == "__main__":
    sys.exit(main())
