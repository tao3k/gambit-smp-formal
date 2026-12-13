"""Source-bound CBMC harnesses for runtime interrupts, GCHT, RC memory, and multi-VM GC."""
from __future__ import annotations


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
