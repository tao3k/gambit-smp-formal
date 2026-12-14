"""Source-bound CBMC harnesses for VM/device cleanup, OS DB leaf mutexes, resize rollback, setup publication, and error formatting."""
from __future__ import annotations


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

#define ___FOREIGN_PTR_LOCK_STRIPES 4
#define ___FOREIGN_PTR_MUT_STRIPE(obj) ((((uintptr_t)(obj)) >> 4) & (___FOREIGN_PTR_LOCK_STRIPES - 1))

typedef struct {{
  int setup_state;
  int vm_list_mut_locked;
  int vm_list_mut_destroyed;
  int foreign_ptr_mut[___FOREIGN_PTR_LOCK_STRIPES];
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
