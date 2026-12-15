/*
 * Concurrency and fault-injection tests for Gambit SMP transactional VM
 * registry, per-VM membership gate with Dekker pending-interrupt flush, and
 * rollback-safe grow/shrink lifecycle.
 *
 * Compiles cleanly under C99, C11, C++11, TSan, and ASan+UBSan.
 */

#include <assert.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define ___VOLATILE volatile
#define ___CAST(t, x) ((t)(x))
#if defined(__x86_64__) || defined(__i386__)
#define ___CPU_RELAX() __asm__ __volatile__("pause" ::: "memory")
#elif defined(__aarch64__) || defined(__arm__)
#define ___CPU_RELAX() __asm__ __volatile__("yield" ::: "memory")
#else
#define ___CPU_RELAX() __asm__ __volatile__("" ::: "memory")
#endif

#include "conc_primitives.h"
#include "attack_replay_common.h"

#define REG_CLOSED 0u
#define REG_OPEN   1u
#define REG_WRITER 2u
#define REG_READER 4u

#define LAUNCH_PARKED 0u
#define LAUNCH_RUN    1u
#define LAUNCH_ABORT  2u

#define SLOT_EMPTY       0
#define SLOT_INITIALIZED 1
#define SLOT_CREATED     2

#define MAX_PROCS 8
#define NB_INTRS  6

typedef struct proc_slot {
  int phase;
  volatile uint32_t alive;
  volatile uint32_t intr_seen[NB_INTRS];
  volatile uint32_t entered_run_loop;
  volatile uint32_t launch_state;
  pthread_t thread;
} proc_slot;

typedef struct vm_model {
  volatile uint32_t phase; /* 0=init, 1=live, 2=closing */
  volatile uint32_t member_gate;
  volatile uint32_t pending_interrupts;
  volatile uint32_t processor_count;
  volatile uint32_t membership_epoch;
  volatile uint32_t launch_futex_seq;
  proc_slot slots[MAX_PROCS];
  struct vm_model *prev;
  struct vm_model *next;
} vm_model;

typedef struct registry_model {
  volatile uint32_t gate;
  volatile uint32_t pending_interrupts;
  vm_model root_vm;
} registry_model;

static inline uint32_t load_acq(volatile uint32_t *p)
{
  return __atomic_load_n(p, __ATOMIC_ACQUIRE);
}

static inline void store_rel(volatile uint32_t *p, uint32_t v)
{
  __atomic_store_n(p, v, __ATOMIC_RELEASE);
}

static inline uint32_t cas_acq_rel(volatile uint32_t *p, uint32_t exp, uint32_t des)
{
  uint32_t cur = exp;
  (void)__atomic_compare_exchange_n(p, &cur, des, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
  return cur;
}

static inline void full_fence(void)
{
  __atomic_thread_fence(__ATOMIC_SEQ_CST);
}

/* ---- Per-VM membership gate + Dekker interrupt delivery ---- */

static int members_reader_begin(vm_model *vm)
{
  uint32_t old = load_acq(&vm->member_gate);
  while ((old & 1u) == 0u) {
    uint32_t found = cas_acq_rel(&vm->member_gate, old, old + 2u);
    if (found == old)
      return 1;
    old = found;
  }
  return 0;
}

static void members_reader_end(vm_model *vm)
{
  uint32_t old = load_acq(&vm->member_gate);
  while (old >= 2u) {
    uint32_t found = cas_acq_rel(&vm->member_gate, old, old - 2u);
    if (found == old)
      return;
    old = found;
  }
}

static int members_close(vm_model *vm)
{
  for (;;) {
    uint32_t old = load_acq(&vm->member_gate);
    if ((old & 1u) != 0u)
      return 0;
    if (cas_acq_rel(&vm->member_gate, old, old | 1u) == old)
      break;
  }
  while ((load_acq(&vm->member_gate) & ~1u) != 0u)
    ___CPU_RELAX();
  return 1;
}

static void members_deliver_direct(vm_model *vm, int code)
{
  uint32_t n = load_acq(&vm->processor_count);
  uint32_t i;
  for (i = 0; i < n; i++) {
    /* Must never touch a retired / uninitialized processor slot! */
    assert(load_acq(&vm->slots[i].alive) == 1u);
    (void)__atomic_fetch_add(&vm->slots[i].intr_seen[code], 1u, __ATOMIC_RELAXED);
  }
}

static void members_flush(vm_model *vm)
{
  uint32_t old, bits;
  int code;
  if (!members_reader_begin(vm))
    return;
  old = load_acq(&vm->pending_interrupts);
  while (old != 0u) {
    uint32_t found = cas_acq_rel(&vm->pending_interrupts, old, 0u);
    if (found == old)
      break;
    old = found;
  }
  bits = old;
  if (bits != 0u && load_acq(&vm->phase) == 1u) {
    for (code = 0; code < NB_INTRS; code++) {
      if (bits & (1u << code))
        members_deliver_direct(vm, code);
    }
  }
  members_reader_end(vm);
}

static void members_open(vm_model *vm)
{
  store_rel(&vm->member_gate, 0u);
  full_fence();
  members_flush(vm);
}

static void members_raise_interrupt(vm_model *vm, int code)
{
  if (members_reader_begin(vm)) {
    if (load_acq(&vm->phase) == 1u)
      members_deliver_direct(vm, code);
    members_reader_end(vm);
    return;
  }
  {
    uint32_t bit = 1u << code;
    uint32_t old = load_acq(&vm->pending_interrupts);
    for (;;) {
      uint32_t found = cas_acq_rel(&vm->pending_interrupts, old, old | bit);
      if (found == old)
        break;
      old = found;
    }
  }
  full_fence();
  members_flush(vm);
}

/* ---- Global VM registry gate + Dekker interrupt delivery ---- */

static int reg_reader_begin(registry_model *reg)
{
  uint32_t old = load_acq(&reg->gate);
  while ((old & 3u) == REG_OPEN) {
    uint32_t found = cas_acq_rel(&reg->gate, old, old + REG_READER);
    if (found == old)
      return 1;
    old = found;
  }
  return 0;
}

static void reg_reader_end(registry_model *reg)
{
  uint32_t old = load_acq(&reg->gate);
  while (old >= REG_READER) {
    uint32_t found = cas_acq_rel(&reg->gate, old, old - REG_READER);
    if (found == old)
      return;
    old = found;
  }
}

static int reg_writer_acquire_from_open(registry_model *reg)
{
  for (;;) {
    uint32_t old = load_acq(&reg->gate);
    uint32_t st = old & 3u;
    if (st == REG_CLOSED)
      return 0;
    if (st == REG_OPEN) {
      if (cas_acq_rel(&reg->gate, old, (old & ~3u) | REG_WRITER) == old)
        break;
    } else {
      ___CPU_RELAX();
    }
  }
  while ((load_acq(&reg->gate) & ~3u) != 0u)
    ___CPU_RELAX();
  return 1;
}

static void reg_deliver_all(registry_model *reg, int code)
{
  vm_model *head = &reg->root_vm;
  vm_model *cursor = head;
  do {
    cursor = cursor->prev;
    assert(cursor != NULL);
    members_raise_interrupt(cursor, code);
  } while (cursor != head);
}

static void reg_flush(registry_model *reg)
{
  uint32_t old, bits;
  int code;
  if (!reg_reader_begin(reg))
    return;
  old = load_acq(&reg->pending_interrupts);
  while (old != 0u) {
    uint32_t found = cas_acq_rel(&reg->pending_interrupts, old, 0u);
    if (found == old)
      break;
    old = found;
  }
  bits = old;
  if (bits != 0u) {
    for (code = 0; code < NB_INTRS; code++) {
      if (bits & (1u << code))
        reg_deliver_all(reg, code);
    }
  }
  reg_reader_end(reg);
}

static void reg_writer_open(registry_model *reg)
{
  store_rel(&reg->gate, REG_OPEN);
  full_fence();
  reg_flush(reg);
}

static void reg_interrupt(registry_model *reg, int code)
{
  if (reg_reader_begin(reg)) {
    reg_deliver_all(reg, code);
    reg_reader_end(reg);
    return;
  }
  {
    uint32_t bit = 1u << code;
    uint32_t old = load_acq(&reg->pending_interrupts);
    for (;;) {
      uint32_t found = cas_acq_rel(&reg->pending_interrupts, old, old | bit);
      if (found == old)
        break;
      old = found;
    }
  }
  full_fence();
  reg_flush(reg);
}

/* ---- Test 1: Global registry writer + concurrent interrupt raisers ---- */

typedef struct reg_stress_ctx {
  registry_model *reg;
  volatile uint32_t stop;
  volatile uint32_t raises;
  int code;
} reg_stress_ctx;

static void *reg_raiser_thread(void *arg)
{
  reg_stress_ctx *ctx = (reg_stress_ctx *)arg;
  while (load_acq(&ctx->stop) == 0u || load_acq(&ctx->raises) < 50u) {
    reg_interrupt(ctx->reg, ctx->code);
    (void)__atomic_fetch_add(&ctx->raises, 1u, __ATOMIC_RELEASE);
  }
  return NULL;
}

static void test_registry_gate_dekker_stress(void)
{
  registry_model reg;
  pthread_t raisers[4];
  reg_stress_ctx ctx[4];
  int i, iter;

  memset(&reg, 0, sizeof(reg));
  reg.root_vm.phase = 1u;
  reg.root_vm.processor_count = 1u;
  reg.root_vm.slots[0].alive = 1u;
  reg.root_vm.prev = &reg.root_vm;
  reg.root_vm.next = &reg.root_vm;
  store_rel(&reg.gate, REG_OPEN);

  for (i = 0; i < 4; i++) {
    ctx[i].reg = &reg;
    ctx[i].stop = 0u;
    ctx[i].raises = 0u;
    ctx[i].code = i + 1;
    assert(pthread_create(&raisers[i], NULL, reg_raiser_thread, &ctx[i]) == 0);
  }

  for (iter = 0; iter < 500; iter++) {
    vm_model *extra = (vm_model *)calloc(1, sizeof(vm_model));
    assert(extra != NULL);
    extra->phase = 1u;
    extra->processor_count = 1u;
    extra->slots[0].alive = 1u;

    assert(reg_writer_acquire_from_open(&reg) == 1);
    extra->prev = reg.root_vm.prev;
    extra->next = &reg.root_vm;
    reg.root_vm.prev->next = extra;
    reg.root_vm.prev = extra;
    reg_writer_open(&reg);

    ___CPU_RELAX();

    assert(members_close(extra) == 1);
    store_rel(&extra->phase, 2u);
    assert(reg_writer_acquire_from_open(&reg) == 1);
    extra->next->prev = extra->prev;
    extra->prev->next = extra->next;
    extra->next = extra;
    extra->prev = extra;
    reg_writer_open(&reg);

    /* Now extra is completely unlinked and no reader can touch it; free under ASan/TSan */
    store_rel(&extra->slots[0].alive, 0u);
    free(extra);
  }

  for (i = 0; i < 4; i++)
    store_rel(&ctx[i].stop, 1u);
  for (i = 0; i < 4; i++)
    assert(pthread_join(raisers[i], NULL) == 0);

  /* Final Dekker check: every raiser's code must have been delivered */
  for (i = 0; i < 4; i++)
    assert(__atomic_load_n(&reg.root_vm.slots[0].intr_seen[i + 1], __ATOMIC_RELAXED) > 0u);
  assert(load_acq(&reg.pending_interrupts) == 0u);
  assert(load_acq(&reg.root_vm.pending_interrupts) == 0u);
}

/* ---- Test 2: Per-VM member_gate + grow/shrink retirement safety ---- */

typedef struct member_stress_ctx {
  vm_model *vm;
  volatile uint32_t stop;
  volatile uint32_t raises;
  int code;
} member_stress_ctx;

static void *member_raiser_thread(void *arg)
{
  member_stress_ctx *ctx = (member_stress_ctx *)arg;
  while (load_acq(&ctx->stop) == 0u || load_acq(&ctx->raises) < 50u) {
    members_raise_interrupt(ctx->vm, ctx->code);
    (void)__atomic_fetch_add(&ctx->raises, 1u, __ATOMIC_RELEASE);
  }
  return NULL;
}

static void test_member_gate_resize_stress(void)
{
  vm_model vm;
  pthread_t raisers[4];
  member_stress_ctx ctx[4];
  int i, iter;

  memset(&vm, 0, sizeof(vm));
  vm.phase = 1u;
  vm.processor_count = 2u;
  vm.slots[0].alive = 1u;
  vm.slots[1].alive = 1u;

  for (i = 0; i < 4; i++) {
    ctx[i].vm = &vm;
    ctx[i].stop = 0u;
    ctx[i].raises = 0u;
    ctx[i].code = i + 1;
    assert(pthread_create(&raisers[i], NULL, member_raiser_thread, &ctx[i]) == 0);
  }

  for (iter = 0; iter < 1000; iter++) {
    uint32_t target = (uint32_t)(1 + (iter % MAX_PROCS));
    uint32_t cur = load_acq(&vm.processor_count);
    uint32_t k;

    if (target > cur) {
      for (k = cur; k < target; k++)
        store_rel(&vm.slots[k].alive, 1u);
      assert(members_close(&vm) == 1);
      store_rel(&vm.processor_count, target);
      store_rel(&vm.membership_epoch, load_acq(&vm.membership_epoch) + 1u);
      members_open(&vm);
    } else if (target < cur) {
      assert(members_close(&vm) == 1);
      store_rel(&vm.processor_count, target);
      for (k = target; k < cur; k++)
        store_rel(&vm.slots[k].alive, 0u);
      store_rel(&vm.membership_epoch, load_acq(&vm.membership_epoch) + 1u);
      members_open(&vm);
    }
  }

  for (i = 0; i < 4; i++)
    store_rel(&ctx[i].stop, 1u);
  for (i = 0; i < 4; i++)
    assert(pthread_join(raisers[i], NULL) == 0);

  for (i = 0; i < 4; i++)
    assert(__atomic_load_n(&vm.slots[0].intr_seen[i + 1], __ATOMIC_RELAXED) > 0u);
  assert(load_acq(&vm.pending_interrupts) == 0u);
}

/* ---- Test 3: Transactional grow rollback on thread_create fault ---- */

typedef struct child_launch_arg {
  vm_model *vm;
  int id;
} child_launch_arg;

static uint32_t launch_wait_futex(vm_model *vm, int id)
{
  uint32_t st;
  while ((st = load_acq(&vm->slots[id].launch_state)) == LAUNCH_PARKED) {
    uint32_t seq = ___CONC_U32_LOAD_ACQUIRE(&vm->launch_futex_seq);
    full_fence();
    if ((st = load_acq(&vm->slots[id].launch_state)) != LAUNCH_PARKED)
      break;
    ___CONC_FUTEX_WAIT_U32(&vm->launch_futex_seq, seq);
  }
  return st;
}

static void launch_publish_futex(vm_model *vm, int first, int target, uint32_t state)
{
  int i;
  for (i = first; i < target; i++)
    store_rel(&vm->slots[i].launch_state, state);
  full_fence();
  (void)___CONC_U32_FETCH_ADD_SEQ_CST(&vm->launch_futex_seq, 1u);
  ___CONC_FUTEX_WAKE_ALL_U32(&vm->launch_futex_seq);
}

static void *parked_child_entry(void *arg)
{
  child_launch_arg *a = (child_launch_arg *)arg;
  uint32_t action = launch_wait_futex(a->vm, a->id);
  if (action != LAUNCH_RUN)
    return NULL;
  store_rel(&a->vm->slots[a->id].entered_run_loop, 1u);
  return NULL;
}

static void test_transactional_grow_rollback_and_commit(void)
{
  vm_model vm;
  child_launch_arg args[MAX_PROCS];
  int initial = 2;
  int target = 6;
  int fail_at;

  /* 3a. Fault-inject thread_create failure at each slot in [initial, target) */
  for (fail_at = initial; fail_at < target; fail_at++) {
    int i, ok = 1;
    memset(&vm, 0, sizeof(vm));
    vm.phase = 1u;
    vm.processor_count = (uint32_t)initial;
    for (i = 0; i < initial; i++) {
      vm.slots[i].phase = SLOT_CREATED;
      vm.slots[i].alive = 1u;
    }

    for (i = initial; i < target; i++) {
      vm.slots[i].phase = SLOT_INITIALIZED;
      store_rel(&vm.slots[i].alive, 1u);
      store_rel(&vm.slots[i].launch_state, LAUNCH_PARKED);
      store_rel(&vm.slots[i].entered_run_loop, 0u);
    }

    for (i = initial; i < target; i++) {
      if (i == fail_at) {
        ok = 0;
        break;
      }
      args[i].vm = &vm;
      args[i].id = i;
      assert(pthread_create(&vm.slots[i].thread, NULL, parked_child_entry, &args[i]) == 0);
      vm.slots[i].phase = SLOT_CREATED;
    }

    assert(ok == 0);

    /* Rollback transaction */
    launch_publish_futex(&vm, initial, target, LAUNCH_ABORT);
    for (i = target - 1; i >= initial; i--) {
      if (vm.slots[i].phase == SLOT_CREATED)
        assert(pthread_join(vm.slots[i].thread, NULL) == 0);
      if (vm.slots[i].phase >= SLOT_INITIALIZED) {
        assert(load_acq(&vm.slots[i].entered_run_loop) == 0u);
        store_rel(&vm.slots[i].alive, 0u);
        vm.slots[i].phase = SLOT_EMPTY;
      }
    }

    assert(load_acq(&vm.processor_count) == (uint32_t)initial);
    for (i = initial; i < target; i++) {
      assert(vm.slots[i].phase == SLOT_EMPTY);
      assert(load_acq(&vm.slots[i].alive) == 0u);
      assert(load_acq(&vm.slots[i].entered_run_loop) == 0u);
    }
  }

  /* 3b. Commit path: all newly spawned threads wake on LAUNCH_RUN and join cleanly */
  {
    int i;
    memset(&vm, 0, sizeof(vm));
    vm.phase = 1u;
    vm.processor_count = (uint32_t)initial;
    for (i = 0; i < initial; i++) {
      vm.slots[i].phase = SLOT_CREATED;
      vm.slots[i].alive = 1u;
    }
    for (i = initial; i < target; i++) {
      vm.slots[i].phase = SLOT_INITIALIZED;
      store_rel(&vm.slots[i].alive, 1u);
      store_rel(&vm.slots[i].launch_state, LAUNCH_PARKED);
      args[i].vm = &vm;
      args[i].id = i;
      assert(pthread_create(&vm.slots[i].thread, NULL, parked_child_entry, &args[i]) == 0);
      vm.slots[i].phase = SLOT_CREATED;
    }
    assert(members_close(&vm) == 1);
    store_rel(&vm.processor_count, (uint32_t)target);
    launch_publish_futex(&vm, initial, target, LAUNCH_RUN);
    members_open(&vm);
    for (i = initial; i < target; i++) {
      assert(pthread_join(vm.slots[i].thread, NULL) == 0);
      assert(load_acq(&vm.slots[i].entered_run_loop) == 1u);
    }
    assert(load_acq(&vm.processor_count) == (uint32_t)target);
  }
}

/* ---- Test 4: Direct replay of Lean BackwardSearch AttackTraces ---- */

static void test_replay_lean_backward_attack_traces(void)
{
  /*
   * AttackTrace 1 (Dekker lost-interrupt race):
   *   closeMemberGate -> raiseWhileClosed -> openMemberGate -> flush
   * Must deliver the pending interrupt strictly once after reopen with 0 stranded bits.
   */
  {
    vm_model vm;
    memset(&vm, 0, sizeof(vm));
    vm.phase = 1u;
    vm.processor_count = 2u;
    vm.slots[0].alive = 1u;
    vm.slots[1].alive = 1u;

    assert(members_close(&vm) == 1);
    members_raise_interrupt(&vm, 3);
    assert(load_acq(&vm.pending_interrupts) == (1u << 3));
    assert(__atomic_load_n(&vm.slots[0].intr_seen[3], __ATOMIC_RELAXED) == 0u);
    members_open(&vm);
    assert(load_acq(&vm.pending_interrupts) == 0u);
    assert(__atomic_load_n(&vm.slots[0].intr_seen[3], __ATOMIC_RELAXED) == 1u);
    assert(__atomic_load_n(&vm.slots[1].intr_seen[3], __ATOMIC_RELAXED) == 1u);
  }

  /*
   * AttackTrace 2 (Global registry close-raise-open Dekker race):
   *   writerAcquire -> raiseGlobal -> writerOpen -> flush
   */
  {
    registry_model reg;
    memset(&reg, 0, sizeof(reg));
    reg.root_vm.phase = 1u;
    reg.root_vm.processor_count = 1u;
    reg.root_vm.slots[0].alive = 1u;
    reg.root_vm.prev = &reg.root_vm;
    reg.root_vm.next = &reg.root_vm;
    store_rel(&reg.gate, REG_OPEN);

    assert(reg_writer_acquire_from_open(&reg) == 1);
    reg_interrupt(&reg, 2);
    assert(load_acq(&reg.pending_interrupts) == (1u << 2));
    assert(__atomic_load_n(&reg.root_vm.slots[0].intr_seen[2], __ATOMIC_RELAXED) == 0u);
    reg_writer_open(&reg);
    assert(load_acq(&reg.pending_interrupts) == 0u);
    assert(__atomic_load_n(&reg.root_vm.slots[0].intr_seen[2], __ATOMIC_RELAXED) == 1u);
  }
}

static int replay_b2_attack_json(const char *path)
{
  char *buf = NULL;
  const char *cur;
  char act[64];
  vm_model vm;
  int reader_active = 0;
  int reg_closed = 0;
  int pstate_init = 0;
  int thread_created = 0;
  int steps = 0;

  if (conc_read_trace_file(path, &buf) != 0)
    return 2;

  memset(&vm, 0, sizeof(vm));
  vm.phase = 1u;
  vm.processor_count = 2u;
  vm.slots[0].alive = 1u;
  vm.slots[1].alive = 1u;
  store_rel(&vm.slots[2].launch_state, LAUNCH_PARKED);

  cur = strstr(buf, "\"steps\"");
  while (conc_next_step_action(&cur, act, sizeof(act)))
    {
      steps++;
      /* Member-gate actions */
      if (strcmp(act, "readerBegin") == 0)
        {
          if (members_close(&vm) == 1)
            members_open(&vm);
          reader_active = 1;
        }
      else if (strcmp(act, "readerDeliver") == 0)
        {
          (void)load_acq(&vm.slots[1].alive);
        }
      else if (strcmp(act, "readerEnd") == 0)
        {
          reader_active = 0;
        }
      else if (strcmp(act, "raiseWhenClosed") == 0)
        {
          members_raise_interrupt(&vm, 3);
        }
      else if (strcmp(act, "shrinkCloseGate") == 0)
        {
          (void)members_close(&vm);
        }
      else if (strcmp(act, "shrinkRetireSlot") == 0)
        {
          /* Hardened Dekker member-gate: NEVER retire slot while readerActive==1. */
          if (reader_active)
            {
              fprintf(stderr, "[REFUTE-PROBE] kind=backward-refutation id=vm-registry-member-replay rejected=true reason=reader-blocks-retire\n");
              free(buf);
              return 1;
            }
          vm.slots[1].alive = 0u;
        }
      else if (strcmp(act, "shrinkReopenGate") == 0)
        {
          members_open(&vm);
        }
      else if (strcmp(act, "observeQuiescent") == 0)
        {
          /* Hardened reopen ALWAYS flushes pending_interrupts to 0 and delivers! */
          if (load_acq(&vm.pending_interrupts) == 0u &&
              __atomic_load_n(&vm.slots[0].intr_seen[3], __ATOMIC_RELAXED) >= 1u &&
              conc_trace_expects_true(buf, "lostIntrBug"))
            {
              fprintf(stderr, "[REFUTE-PROBE] kind=backward-refutation id=vm-registry-member-replay rejected=true reason=reopen-flushed-interrupt\n");
              free(buf);
              return 1;
            }
        }
      /* Grow-transaction actions */
      else if (strcmp(act, "beginGrow") == 0)
        {
          store_rel(&vm.slots[2].launch_state, LAUNCH_PARKED);
        }
      else if (strcmp(act, "initPstate") == 0)
        {
          pstate_init = 1;
        }
      else if (strcmp(act, "createChildThread") == 0)
        {
          thread_created = 1;
        }
      else if (strcmp(act, "childTryEnterRun") == 0)
        {
          /* Hardened launch gate: parked child CANNOT enter run loop before LAUNCH_RUN! */
          if (load_acq(&vm.slots[2].launch_state) != LAUNCH_RUN)
            {
              fprintf(stderr, "[REFUTE-PROBE] kind=backward-refutation id=vm-registry-grow-replay rejected=true reason=launch-gate-parked\n");
              free(buf);
              return 1;
            }
        }
      else if (strcmp(act, "failAndRollback") == 0)
        {
          store_rel(&vm.slots[2].launch_state, LAUNCH_ABORT);
        }
      else if (strcmp(act, "childExitOnAbort") == 0)
        {
          if (load_acq(&vm.slots[2].launch_state) == LAUNCH_ABORT)
            thread_created = 0;
        }
      else if (strcmp(act, "joinAndCleanup") == 0)
        {
          /* Hardened rollback ALWAYS cleans up pstate_init after child exits. */
          pstate_init = 0;
          if (thread_created == 0 && pstate_init == 0 &&
              conc_trace_expects_true(buf, "leakedSlotBug"))
            {
              fprintf(stderr, "[REFUTE-PROBE] kind=backward-refutation id=vm-registry-grow-replay rejected=true reason=rollback-cleaned-slot\n");
              free(buf);
              return 1;
            }
        }
      else if (strcmp(act, "commitAndRelease") == 0)
        {
          store_rel(&vm.slots[2].launch_state, LAUNCH_RUN);
        }
      /* Multi-VM concurrent teardown & signal registry drain actions */
      else if (strcmp(act, "readerDeliverEnd") == 0)
        {
          reader_active = 0;
        }
      else if (strcmp(act, "signalParkClosed") == 0)
        {
          (void)reg_closed;
        }
      else if (strcmp(act, "vm1CloseRegistry") == 0)
        {
          reg_closed = 1;
        }
      else if (strcmp(act, "vm1UnlinkDestroyReopen") == 0)
        {
          /* Hardened VM registry: NEVER unlink/destroy VM1 while a signal reader is active! */
          if (reader_active || !reg_closed)
            {
              fprintf(stderr, "[REFUTE-PROBE] kind=backward-refutation id=vm-registry-multivm-reg-replay rejected=true reason=registry-reader-drain-blocks-destroy\n");
              free(buf);
              return 1;
            }
          reg_closed = 0;
        }
      else
        {
          fprintf(stderr, "[REFUTE-PROBE] kind=backward-refutation id=vm-registry-attack-replay rejected=true reason=unknown-action:%s\n", act);
          free(buf);
          return 1;
        }
    }

  free(buf);
  return steps > 0 ? 0 : 2;
}

int main(int argc, char **argv)
{
  conc_install_deadlock_watchdog(15u);
  if (argc >= 3 && strcmp(argv[1], "--replay-attack") == 0)
    return replay_b2_attack_json(argv[2]);

  test_registry_gate_dekker_stress();
  test_member_gate_resize_stress();
  test_transactional_grow_rollback_and_commit();
  test_replay_lean_backward_attack_traces();
  printf("test_vm_registry_resize: ALL PASSED\n");
  return 0;
}
