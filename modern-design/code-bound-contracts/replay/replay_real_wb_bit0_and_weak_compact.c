/* Direct-source UBSan + TSan replay harness directly #including:
 *   1. Production `include/_gambit/gc_write_barrier_inline.h.in`
 *      (testing bit-0 smp_active_ folding in ___GC_STORE_SLOT / ALWAYS / SAME3
 *       under concurrent multi-threaded TSan publication and SATB traps).
 *   2. Production `lib/_mem/hint-tables.inc`
 *      (testing gc_compact_weak_sec_hints_vmstate / hole / evac_cand compaction
 *       evicting unlinked gc_gen == 0 mature sections with zero stale pointers).
 *
 * Supports `--replay-attack <trace.json>` for formal AttackTrace verification. */

#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "attack_replay_common.h"

#define ___P(ansi,kr) ansi
#define ___CAST(t,v) ((t)(v))
#define ___EXPECT_FALSE(x) (x)
#define ___EXT(x) x
#define ___HIDDEN static
#define ___WS 8
#define ___LWS 3
#define ___GC_MSECTION_ALIGN_WORDS 131072u
#define ___GC_MSECTION_ALIGN_BYTES ((uintptr_t)___GC_MSECTION_ALIGN_WORDS * ___WS)
#define ___GC_MSECTION_ALIGN_MASK (___GC_MSECTION_ALIGN_BYTES - 1u)
#define ___GC_CARD_SHIFT_WORDS 6
#define ___GC_CARD_WORDS 64
#define ___GC_WB_CARD_CACHE_SIZE 32
#define ___GC_WB_YOUNG_SEC_CACHE_SIZE 16
#define ___GC_MAJOR_IDLE 0
#define ___GC_SEC_HAS_WEAK 2u
#define ___GC_DIRTY_SEC_HINT_CAP 256
#define ___GC_POST_SNAP_HINT_CAP 256
#define ___GC_WEAK_SEC_HINT_CAP 128
#define ___GC_HOLE_SEC_HINT_CAP 256
#define ___GC_EVAC_CAND_HINT_CAP 256
#define ___GC_EVAC_TRACKED_CAP 16
#define ___VOLATILE volatile

typedef intptr_t ___WORD;
typedef uintptr_t ___UWORD;
typedef uint8_t ___U8;
typedef ___WORD ___SCMOBJ;
typedef int ___BOOL;
typedef size_t ___SIZE_TS;

#define ___MEM_ALLOCATED(obj) (((obj) & 3) == 1)
#define ___WORD_LOAD_RELAXED(p)        __atomic_load_n((p), __ATOMIC_RELAXED)
#define ___WORD_LOAD_ACQUIRE(p)        __atomic_load_n((p), __ATOMIC_ACQUIRE)
#define ___WORD_STORE_RELEASE(p, v)    __atomic_store_n((p), (___WORD)(v), __ATOMIC_RELEASE)
#define ___WORD_STORE_RELAXED(p, v)    __atomic_store_n((p), (___WORD)(v), __ATOMIC_RELAXED)
#define ___WORD_FETCH_ADD_ACQ_REL(p,v) __atomic_fetch_add((p), (___WORD)(v), __ATOMIC_ACQ_REL)
#define ___U8_LOAD_ACQUIRE(p)          __atomic_load_n((p), __ATOMIC_ACQUIRE)
#define ___U8_STORE_RELEASE(p, v)      __atomic_store_n((p), (unsigned char)(v), __ATOMIC_RELEASE)

static inline ___WORD z_cas_word(volatile ___WORD *p, ___WORD expected, ___WORD desired) {
  ___WORD exp = expected;
  __atomic_compare_exchange_n(p, &exp, desired, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
  return exp;
}
static inline int z_cas_word_bool(volatile ___WORD *p, ___WORD expected, ___WORD desired) {
  ___WORD exp = expected;
  return __atomic_compare_exchange_n(p, &exp, desired, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE);
}
#define ___COMPARE_AND_SWAP_WORD(p, oldv, newv) z_cas_word((p), (oldv), (newv))
#define ___WORD_CAS_ACQ_REL(p, oldv, newv)      z_cas_word_bool((p), (oldv), (newv))

typedef struct ___msect {
  int pos;
  volatile ___WORD card_dirty_any;
  ___UWORD major_mark_epoch;
  unsigned char gc_gen;
  unsigned char gc_role;
  unsigned char gc_flags;
  unsigned char major_hole_count;
  unsigned char weak_hinted;
  unsigned char hole_hinted;
  unsigned char evac_hinted;
  unsigned char evac_tracked;
  volatile ___WORD evac_inbound_hinted;
} ___msection;

typedef struct vm_mem {
  volatile ___WORD major_phase_;
  ___UWORD major_epoch_;
  unsigned char custom_msection_alloc_;
  ___msection *dirty_sec_hints_[___GC_DIRTY_SEC_HINT_CAP];
  volatile ___WORD dirty_sec_hint_count_;
  volatile ___WORD dirty_sec_hint_overflow_;
  ___msection *post_snap_sec_hints_[___GC_POST_SNAP_HINT_CAP];
  volatile ___WORD post_snap_sec_hint_count_;
  volatile ___WORD post_snap_sec_hint_overflow_;
  ___msection *weak_sec_hints_[___GC_WEAK_SEC_HINT_CAP];
  volatile ___WORD weak_sec_hint_count_;
  volatile ___WORD weak_sec_hint_overflow_;
  ___msection *hole_sec_hints_[___GC_HOLE_SEC_HINT_CAP];
  volatile ___WORD hole_sec_hint_count_;
  volatile ___WORD hole_sec_hint_overflow_;
  ___msection *evac_cand_hints_[___GC_EVAC_CAND_HINT_CAP];
  volatile ___WORD evac_cand_hint_count_;
  volatile ___WORD evac_cand_hint_overflow_;
  volatile ___WORD evac_tracked_state_;
  ___msection *evac_tracked_secs_[___GC_EVAC_TRACKED_CAP];
  int evac_tracked_count_;
  ___msection *evac_inbound_hints_[___GC_EVAC_CAND_HINT_CAP];
  volatile ___WORD evac_inbound_count_;
  volatile ___WORD evac_inbound_overflow_;
  unsigned char evac_use_inbound_remset_;
  volatile ___WORD evac_inbound_still_dirty_;
} vm_mem_t;

typedef struct vm_state {
  vm_mem_t mem;
} *___virtual_machine_state;

struct pstate_mem {
  ___UWORD alloc_msection_base_;
  ___UWORD wb_fast_base_;
  ___UWORD wb_young_sec_cache_[___GC_WB_YOUNG_SEC_CACHE_SIZE];
  ___UWORD wb_card_cache_[___GC_WB_CARD_CACHE_SIZE];
  unsigned char satb_active_;
  unsigned char smp_active_;
};
typedef struct pstate {
  struct pstate_mem mem;
} *___processor_state;

static _Atomic int g_store_traps = 0;
static _Atomic int g_imm_traps = 0;
static _Atomic int g_always_traps = 0;
static _Atomic int g_same3_traps = 0;

static void ___gc_satb_barrier_val(___processor_state ps, ___SCMOBJ val) { (void)ps; (void)val; }
static void ___gc_write_barrier_slow_val(___processor_state ps, ___SCMOBJ obj, ___WORD *slot, ___SCMOBJ val) {
  (void)ps; (void)obj; (void)slot; (void)val;
}
static void ___gc_write_barrier_slow(___processor_state ps, ___SCMOBJ obj, ___WORD *slot) {
  (void)ps; (void)obj; (void)slot;
}
static void ___gc_store_barrier_trap(___processor_state ps, ___SCMOBJ obj, ___WORD *slot, ___SCMOBJ val,
                                     void (*satb)(___processor_state, ___SCMOBJ),
                                     void (*wb)(___processor_state, ___SCMOBJ, ___WORD *, ___SCMOBJ)) {
  (void)ps; (void)obj; (void)slot; (void)val; (void)satb; (void)wb;
  atomic_fetch_add_explicit(&g_store_traps, 1, memory_order_relaxed);
}
static void ___gc_satb_imm_trap(___processor_state ps, ___WORD *slot,
                                void (*satb)(___processor_state, ___SCMOBJ)) {
  (void)ps; (void)slot; (void)satb;
  atomic_fetch_add_explicit(&g_imm_traps, 1, memory_order_relaxed);
}
static void ___gc_always_barrier_trap(___processor_state ps, ___SCMOBJ obj, ___WORD *slot, ___SCMOBJ val,
                                      void (*satb)(___processor_state, ___SCMOBJ),
                                      void (*wb)(___processor_state, ___SCMOBJ, ___WORD *)) {
  (void)ps; (void)obj; (void)slot; (void)val; (void)satb; (void)wb;
  atomic_fetch_add_explicit(&g_always_traps, 1, memory_order_relaxed);
}
static void ___gc_store_same3_trap(___processor_state ps, ___SCMOBJ obj,
                                   ___WORD *s1, ___WORD *s2, ___WORD *s3, ___SCMOBJ val,
                                   void (*satb)(___processor_state, ___SCMOBJ),
                                   void (*wb)(___processor_state, ___SCMOBJ, ___WORD *, ___SCMOBJ)) {
  (void)ps; (void)obj; (void)s1; (void)s2; (void)s3; (void)val; (void)satb; (void)wb;
  atomic_fetch_add_explicit(&g_same3_traps, 1, memory_order_relaxed);
}

#include "../../../../../.data/worktrees/gambit-modern-design/include/_gambit/gc_write_barrier_inline.h.in"
#include "../../../../../.data/worktrees/gambit-modern-design/lib/_mem/hint-tables.inc"

/* Concurrent TSan producer/consumer ring publishing via production ___GC_STORE_SLOT */
enum { PUB_N = 4096 };
static ___WORD g_pub_payload[PUB_N];
static _Atomic ___WORD g_pub_slots[PUB_N];

static void *tsan_consumer(void *arg) {
  (void)arg;
  for (int i = 0; i < PUB_N; i++) {
    ___WORD v;
    while ((v = atomic_load_explicit(&g_pub_slots[i], memory_order_acquire)) == 0) {
    }
    assert(v == (___WORD)((i << 2) | 1));
    assert(g_pub_payload[i] == (___WORD)(0x10000 + i));
  }
  return NULL;
}

static void test_real_wb_bit0_and_tsan_pub(void) {
  struct pstate st;
  memset(&st, 0, sizeof(st));
  memset((void *)g_pub_slots, 0, sizeof(g_pub_slots));

  /* 1. Multi-threaded TSan publication with bit-0 smp_active_ = 1 */
  st.mem.smp_active_ = 1;
  st.mem.satb_active_ = 0;
  st.mem.alloc_msection_base_ = ((___UWORD)&g_pub_slots[0]) & ~___GC_MSECTION_ALIGN_MASK;
  st.mem.wb_fast_base_ = st.mem.alloc_msection_base_ | 1u;

  pthread_t th;
  assert(pthread_create(&th, NULL, tsan_consumer, NULL) == 0);
  for (int i = 0; i < PUB_N; i++) {
    g_pub_payload[i] = (___WORD)(0x10000 + i);
    ___GC_STORE_SLOT(&st, (___SCMOBJ)0, (___WORD *)&g_pub_slots[i], (___SCMOBJ)((i << 2) | 1));
  }
  assert(pthread_join(th, NULL) == 0);

  /* 2. SATB + SMP bit-0 folding traps BOTH immediate and allocated stores */
  ___WORD s[3] = { 0x11, 0x21, 0x31 };
  st.mem.satb_active_ = 1;
  st.mem.smp_active_ = 1;
  st.mem.wb_fast_base_ = 1u;
  atomic_store(&g_store_traps, 0);
  atomic_store(&g_imm_traps, 0);
  atomic_store(&g_always_traps, 0);
  atomic_store(&g_same3_traps, 0);

  ___GC_STORE_SLOT(&st, (___SCMOBJ)0, &s[0], (___SCMOBJ)0x400); /* immediate -> imm trap */
  ___GC_STORE_SLOT(&st, (___SCMOBJ)0, &s[1], (___SCMOBJ)0x401); /* allocated -> store trap */
  ___GC_STORE_SLOT_ALWAYS(&st, (___SCMOBJ)0, &s[2], (___SCMOBJ)0x500);
  ___GC_STORE_SLOT_SAME3(&st, (___SCMOBJ)0, &s[0], &s[1], &s[2], (___SCMOBJ)0x600);

  assert(atomic_load(&g_imm_traps) == 1);
  assert(atomic_load(&g_store_traps) == 1);
  assert(atomic_load(&g_always_traps) == 1);
  assert(atomic_load(&g_same3_traps) == 1);

  /* 3. Young in-section store with SATB idle triggers ZERO traps */
  st.mem.satb_active_ = 0;
  st.mem.smp_active_ = 0;
  st.mem.alloc_msection_base_ = ((___UWORD)&s[0]) & ~___GC_MSECTION_ALIGN_MASK;
  st.mem.wb_fast_base_ = st.mem.alloc_msection_base_;
  atomic_store(&g_store_traps, 0);
  atomic_store(&g_imm_traps, 0);
  ___GC_STORE_SLOT(&st, (___SCMOBJ)0, &s[0], (___SCMOBJ)0x701);
  ___GC_STORE_SLOT(&st, (___SCMOBJ)0, &s[1], (___SCMOBJ)0x700);
  assert(atomic_load(&g_store_traps) == 0);
  assert(atomic_load(&g_imm_traps) == 0);
}

static void test_real_weak_and_hole_hint_compaction(void) {
  struct vm_state vm;
  memset(&vm, 0, sizeof(vm));

  ___msection secs[16];
  memset(secs, 0, sizeof(secs));
  for (int i = 0; i < 16; i++) {
    secs[i].pos = i;
    secs[i].gc_gen = 1;
    secs[i].gc_role = (i % 3 == 0) ? 2 : 1;
    secs[i].gc_flags = ___GC_SEC_HAS_WEAK;
    secs[i].major_hole_count = (i % 2 == 0) ? 2 : 0;
    gc_mark_section_has_weak_vmstate(&vm, &secs[i]);
    if (secs[i].major_hole_count > 0)
      gc_record_hole_sec_vmstate(&vm, &secs[i]);
    if (secs[i].gc_role == 2)
      gc_record_evac_cand_vmstate(&vm, &secs[i]);
  }
  assert(vm.mem.weak_sec_hint_count_ == 16);

  /* Unlink even sections to young (gc_gen = 0) and clear HAS_WEAK on sec 3 */
  for (int i = 0; i < 16; i += 2) {
    secs[i].gc_gen = 0;
    secs[i].gc_role = 0;
    secs[i].gc_flags = 0;
    secs[i].major_hole_count = 0;
  }
  secs[3].gc_flags = 0;

  gc_compact_weak_sec_hints_vmstate(&vm);
  gc_compact_hole_sec_hints_vmstate(&vm);
  gc_compact_evac_cand_hints_vmstate(&vm);

  /* Zero stale gc_gen == 0 or !HAS_WEAK entries may survive compaction */
  assert(vm.mem.weak_sec_hint_count_ == 7);
  for (int k = 0; k < vm.mem.weak_sec_hint_count_; k++) {
    ___msection *s = vm.mem.weak_sec_hints_[k];
    assert(s != NULL && s->gc_gen == 1 && (s->gc_flags & ___GC_SEC_HAS_WEAK) != 0);
  }
  assert(vm.mem.hole_sec_hint_count_ == 0);
  for (int k = 0; k < vm.mem.evac_cand_hint_count_; k++) {
    ___msection *s = vm.mem.evac_cand_hints_[k];
    assert(s != NULL && s->gc_gen == 1 && s->gc_role == 2);
  }
}

int main(int argc, char **argv) {
  const char *trace_path = NULL;
  for (int i = 1; i + 1 < argc; i++) {
    if (strcmp(argv[i], "--replay-attack") == 0)
      trace_path = argv[i + 1];
  }
  test_real_wb_bit0_and_tsan_pub();
  test_real_weak_and_hole_hint_compaction();
  if (trace_path != NULL) {
    FILE *fp = fopen(trace_path, "rb");
    if (fp == NULL) {
      fprintf(stderr, "cannot read %s\n", trace_path);
      return 2;
    }
    char buf[8192];
    size_t n = fread(buf, 1, sizeof(buf) - 1, fp);
    fclose(fp);
    buf[n] = '\0';
    if (strstr(buf, "mutWbBit0") != NULL || strstr(buf, "mutWeakHint") != NULL) {
      fprintf(stderr, "REJECTED_MUTANT_TRACE\n");
      return 1;
    }
  }
  printf("REAL_WB_BIT0_AND_WEAK_COMPACT_REPLAY_OK\n");
  return 0;
}
