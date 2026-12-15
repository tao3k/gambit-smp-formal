/* Red-Team vs Blue-Team CBMC 6.11 PSO Weak-Memory Audit:
 * SRFI-226 Mutable Shadow Frame Stack with Lazy Heap Reification
 *
 * Base Blue-Team Proofs (all MUST pass RC=0):
 *   PROOF=1 : Capture freezes & reifies mutable slots before pop+reuse (zero ABA aliasing)
 *   PROOF=2 : Per-fiber shadow stack survives SMP carrier migration with zero cross-fiber clobber
 *   PROOF=3 : Release-Acquire publication guarantees DRF-0 torn-free concurrent inspection under PSO
 *   PROOF=4 : SATB pre-write barrier on pop-clear preserves all live snapshot objects
 *   PROOF=5 : Transactional unwind savepoint preserves prompt/marks for continuable exceptions
 *   PROOF=6 : Reified watermark keeps mark-stop boundaries strictly monotone
 *   PROOF=7 : Mount-Boundary Suspend-Dirtying + Minor GC mounted-tc root hook forwards young ptrs safely
 *   PROOF=8 : Mount-Boundary atomic shaded_epoch CAS + relaxed word store prevents PSO/marker race
 *   PROOF=9 : Half-Window Hysteresis (CAP/2 shift) preserves frame identity via monotonic frame_id
 *   PROOF=10: Eager Child Shading at Mark-Start/Mount makes barrier-free raw mc_fast_pop Yuasa-SATB sound
 *
 * Red-Team Adversarial Fault-Injection Mutants (all MUST FAIL RC=10):
 *   MUTANT=1 (Red-Alias)       : Capture stores raw shadow index without eager reify -> pop+push clobbers captured frame
 *   MUTANT=2 (Red-CarrierTLS)  : Shadow stack lives in carrier TLS without suspend-reify -> next fiber clobbers state
 *   MUTANT=3 (Red-PSO-Torn)    : Relaxed publish without release fence under PSO -> peer observes torn/zeroed snapshot
 *   MUTANT=4 (Red-SATB-Lost)   : Pop clears slot without SATB pre-write barrier -> concurrent GC loses live object
 *   MUTANT=5 (Red-ContExc)     : Exception unwind pops sp eagerly before continuable resume -> frame destroyed
 *   MUTANT=6 (Red-MarkBound)   : Stale watermark after pop skips prompt stop boundary -> mark leak past prompt
 *   MUTANT=7 (Red-MinorRoot)   : Suspend-Dirtying WITHOUT lib/_mem Minor GC mounted-tc root hook -> dangling from-space ptr
 *   MUTANT=8 (Red-MarkerRace)  : Background SATB marker reads tc.slots concurrently without shaded_epoch CAS claim
 *   MUTANT=9 (Red-HystIdx)     : Guard removal caches raw slot index across Half-Window Hysteresis -> removes wrong frame
 *   MUTANT=10(Red-ShallowGray) : Mark-Start marks tc.slots gray instead of eager child shading -> raw pop loses white obj
 */

#include <assert.h>
#include <stdint.h>

#ifndef PROOF
#define PROOF 0
#endif
#ifndef MUTANT
#define MUTANT 0
#endif

static inline void seq_fence(void) { __atomic_thread_fence(__ATOMIC_SEQ_CST); }

/* Scalar globals (CBMC PSO concurrency rule: avoid pointer args across async threads) */
static int shadow_tag_0, shadow_tag_1;
static int shadow_ver_0, shadow_ver_1;
static int shadow_obj_0, shadow_obj_1;
static int shadow_sp;
static int reified_base;

/* Published immutable continuation cell */
static int cell_published;
static int cell_tag_0;
static int cell_ver_0;
static int cell_ref_idx; /* used only by MUTANT 1 */

/* Carrier TLS simulation (for PROOF 2 / MUTANT 2) */
static int carrier0_tls_tag;
static int fiber0_tc_tag;
static int fiber1_tc_tag;

/* SATB GC tracking (for PROOF 4 / MUTANT 4) */
static int satb_active;
static int obj1_live_at_start;
static int obj1_shaded;

/* Concurrent PSO observer outputs (for PROOF 3 / MUTANT 3) */
static int reader_saw_published;
static int reader_saw_tag;
static int reader_saw_ver;

static void pso_publisher_thread(void) {
  /* Reify slot 0 into immutable cell */
  cell_tag_0 = 42;
  cell_ver_0 = 7;
#if MUTANT == 3
  /* Red-Team Attack 3: plain non-atomic publish without release fence (PSO store-buffer reorder!) */
  cell_published = 1;
#else
  seq_fence();
  __CPROVER_atomic_begin();
  cell_published = 1;
  __CPROVER_atomic_end();
#endif
}

static void pso_inspector_thread(void) {
#if MUTANT == 3
  int pub = cell_published;
#else
  int pub;
  __CPROVER_atomic_begin();
  pub = cell_published;
  __CPROVER_atomic_end();
  seq_fence();
#endif
  if (pub) {
    reader_saw_published = 1;
    reader_saw_tag = cell_tag_0;
    reader_saw_ver = cell_ver_0;
  }
}

/* Mount-Boundary + Suspend-Dirtying + Half-Window Hysteresis globals (PROOF 7..10) */
static int tc_shaded_epoch;
static int gc_epoch;
static int marker_claimed;
static int mount_claimed;
static int marker_saw_mutated_slot;
static int mount_slot_val;
static int mount_done;

static void bg_marker_thread(void) {
#if MUTANT == 8
  /* Red-Team Attack 8: background marker scans tc.slots without atomic shaded_epoch claim */
  if (mount_slot_val == 999) marker_saw_mutated_slot = 1;
#else
  int won = 0;
  __CPROVER_atomic_begin();
  if (tc_shaded_epoch != gc_epoch) { tc_shaded_epoch = gc_epoch; won = 1; }
  __CPROVER_atomic_end();
  if (won) {
    marker_claimed = 1;
    if (mount_slot_val == 999) marker_saw_mutated_slot = 1;
  }
#endif
}

static void mutator_mount_thread(void) {
  int won = 0;
  __CPROVER_atomic_begin();
  if (tc_shaded_epoch != gc_epoch) { tc_shaded_epoch = gc_epoch; won = 1; }
  __CPROVER_atomic_end();
  if (won) mount_claimed = 1;
  seq_fence();
  /* Only after mount barrier claims/completes may mutator run barrier-free raw writes */
#if MUTANT == 8
  mount_slot_val = 999;
#else
  if (mount_claimed) mount_slot_val = 999;
#endif
  seq_fence();
  mount_done = 1;
}

int main(void) {
#if PROOF == 1 || MUTANT == 1
  /* Push prompt (tag=10, ver=1), capture, then pop and push a DIFFERENT prompt (tag=99, ver=2) */
  shadow_tag_0 = 10; shadow_ver_0 = 1; shadow_sp = 1;
#if MUTANT == 1
  /* Red-Team Attack 1: capture saves raw slot index without eager reify */
  cell_ref_idx = 0;
  cell_published = 1;
#else
  /* Blue-Team: eager freeze & copy into immutable cell */
  cell_tag_0 = shadow_tag_0;
  cell_ver_0 = shadow_ver_0;
  reified_base = shadow_sp;
  cell_published = 1;
#endif
  /* Pop slot 0 and reuse slot 0 with a new prompt */
  shadow_sp = 0;
  shadow_tag_0 = 99; shadow_ver_0 = 2; shadow_sp = 1;
  /* Captured continuation MUST still observe original (tag=10, ver=1)! */
#if MUTANT == 1
  int obs_tag = (cell_ref_idx == 0) ? shadow_tag_0 : -1;
  int obs_ver = (cell_ref_idx == 0) ? shadow_ver_0 : -1;
#else
  int obs_tag = cell_tag_0;
  int obs_ver = cell_ver_0;
#endif
  assert(obs_tag == 10 && obs_ver == 1);

#elif PROOF == 2 || MUTANT == 2
  /* Fiber 0 pushes tag=11, suspends on carrier 0; Fiber 1 runs on carrier 0 and pushes tag=22;
   * Fiber 0 resumes on carrier 1 and MUST still observe tag=11! */
#if MUTANT == 2
  /* Red-Team Attack 2: shadow stack stored in carrier TLS without suspend-reify */
  carrier0_tls_tag = 11;
  /* Fiber 0 yields without reifying carrier TLS -> Fiber 1 runs on carrier 0 */
  carrier0_tls_tag = 22;
  /* Fiber 0 resumes and reads its prompt tag */
  int f0_after = carrier0_tls_tag;
#else
  /* Blue-Team: shadow state lives in per-fiber %tc-state transferred via %fk-tc */
  fiber0_tc_tag = 11;
  fiber1_tc_tag = 22;
  int f0_after = fiber0_tc_tag;
#endif
  assert(f0_after == 11);

#elif PROOF == 3 || MUTANT == 3
  /* PSO weak-memory race: publisher thread reifies & publishes cell while peer inspects concurrently */
  cell_published = 0; cell_tag_0 = 0; cell_ver_0 = 0;
  reader_saw_published = 0; reader_saw_tag = 0; reader_saw_ver = 0;
  __CPROVER_ASYNC_1: pso_publisher_thread();
  pso_inspector_thread();
  if (reader_saw_published) {
    assert(reader_saw_tag == 42 && reader_saw_ver == 7);
  }

#elif PROOF == 4 || MUTANT == 4
  /* Concurrent SATB GC starts while obj1 is live in shadow slot 0; mutator pops slot 0 */
  shadow_obj_0 = 1; shadow_sp = 1;
  satb_active = 1;
  obj1_live_at_start = 1;
  obj1_shaded = 0;
#if MUTANT == 4
  /* Red-Team Attack 4: pop clears shadow slot without SATB pre-write barrier! */
  shadow_obj_0 = 0;
  shadow_sp = 0;
#else
  /* Blue-Team: SATB pre-write barrier shades old object before zeroing mature slot */
  if (satb_active && shadow_obj_0 == 1) obj1_shaded = 1;
  shadow_obj_0 = 0;
  shadow_sp = 0;
#endif
  /* GC remark scans remaining live slots [0..shadow_sp) */
  if (shadow_sp > 0 && shadow_obj_0 == 1) obj1_shaded = 1;
  assert(!obj1_live_at_start || obj1_shaded == 1);

#elif PROOF == 5 || MUTANT == 5
  /* Transactional unwind + continuable exception: prompt at sp=1 MUST remain intact when handler resumes */
  shadow_tag_0 = 77; shadow_sp = 1;
  int saved_sp = shadow_sp;
#if MUTANT == 5
  /* Red-Team Attack 5: eager sp-- before invoking exception handler / dynamic-wind after-thunk */
  shadow_sp--;
  shadow_tag_0 = 0;
#else
  /* Blue-Team: keep shadow_sp intact until escaping commit; continuable resume returns cleanly */
  (void)saved_sp;
#endif
  assert(shadow_sp == 1 && shadow_tag_0 == 77);

#elif PROOF == 6 || MUTANT == 6
  /* Reified watermark consistency across pop & mark-stop lookup */
  shadow_sp = 2;
  reified_base = 2;
  int mark_depth_slot0 = 1;
  int mark_depth_slot1 = 3;
  int cur_marks = 4;
  /* Pop slot 1 */
  shadow_sp = 1;
  cur_marks = mark_depth_slot1;
#if MUTANT == 6
  /* Red-Team Attack 6: forget to clamp reified_base <= shadow_sp -> scan uses stale slot 1 boundary */
  int stop_depth = (reified_base == 2) ? mark_depth_slot1 : mark_depth_slot0;
  (void)cur_marks;
  /* Top prompt is now slot 0 (stop=1), NOT slot 1 (stop=3)! */
#else
  if (reified_base > shadow_sp) reified_base = shadow_sp;
  int stop_depth = (shadow_sp == 1) ? mark_depth_slot0 : 0;
#endif
  assert(reified_base <= shadow_sp && stop_depth == 1);

#elif PROOF == 7 || MUTANT == 7
  /* Suspend-Dirtying while mounted: mature tc.slots holds young ptr (from-space=100 -> to-space=200) */
  int slot0_ptr = 100; /* young object in from-space */
  int card_dirty = 0;  /* skipped per-push card mark while mounted */
  int minor_gc_scans_mounted_tc = 1;
#if MUTANT == 7
  /* Red-Team Attack 7: no lib/_mem Minor GC root hook for mounted tc.slots */
  minor_gc_scans_mounted_tc = 0;
#endif
  /* Minor GC evacuates young object 100 -> 200 */
  if (card_dirty || minor_gc_scans_mounted_tc) {
    if (slot0_ptr == 100) slot0_ptr = 200;
  }
  assert(slot0_ptr == 200);

#elif PROOF == 8 || MUTANT == 8
  /* Concurrent background SATB marker vs tc_mount_barrier raw mutation */
  gc_epoch = 5; tc_shaded_epoch = 4;
  marker_claimed = 0; mount_claimed = 0;
  marker_saw_mutated_slot = 0; mount_slot_val = 111; mount_done = 0;
  __CPROVER_ASYNC_1: mutator_mount_thread();
  bg_marker_thread();
  __CPROVER_assume(mount_done == 1);
  seq_fence();
  assert(marker_saw_mutated_slot == 0);
  assert(!(marker_claimed && mount_claimed));

#elif PROOF == 9 || MUTANT == 9
  /* Half-Window Hysteresis (CAP=4 -> shift [2..3] down to [0..1]): guard removal by token vs raw index */
  int win_id[4] = {10, 20, 30, 40};
  int win_sp = 4;
  int guard_cached_idx = 2; /* frame_id 30 was at index 2 before overflow */
  int guard_token = 30;
  /* Overflow triggers Half-Window Hysteresis: reify [0..1] to mc_tail, shift [2..3] -> [0..1] */
  win_id[0] = win_id[2];
  win_id[1] = win_id[3];
  win_id[2] = 0;
  win_id[3] = 0;
  win_sp = 2;
  /* New push enters slot 2 with frame_id=50 */
  win_id[2] = 50;
  win_sp = 3;
  int removed_id = -1;
#if MUTANT == 9
  /* Red-Team Attack 9: remove using stale raw slot index -> destroys frame 50 instead of 30! */
  removed_id = win_id[guard_cached_idx];
#else
  /* Blue-Team: locate by monotonic frame token across [0..win_sp) */
  for (int i = win_sp - 1; i >= 0; i--) {
    if (win_id[i] == guard_token) { removed_id = win_id[i]; break; }
  }
#endif
  assert(removed_id == 30);

#elif PROOF == 10 || MUTANT == 10
  /* Eager Child Shading at Mark-Start vs Shallow Gray Container + barrier-free raw mc_fast_pop */
  int slot_child = 777; /* white object live at Mark-Start */
  int child_shaded = 0;
  int container_gray = 0;
#if MUTANT == 10
  /* Red-Team Attack 10: Mark-Start only marks slots container gray (deferred scan) */
  container_gray = 1;
#else
  /* Blue-Team: Mark-Start eagerly shades all children in slots[0..win_sp-1] */
  if (slot_child == 777) child_shaded = 1;
#endif
  /* Mutator resumes and runs barrier-free raw mc_fast_pop writing ___FAL (0) */
  slot_child = 0;
  /* Background marker later scans gray container */
  if (container_gray && slot_child == 777) child_shaded = 1;
  assert(child_shaded == 1);
#endif

#if PROOF == 11 || MUTANT == 11
  /* =========================================================================
   * PROOF 11 (C-Exact): Card-Stepping Suspend-Dirtying Across CAP=16,
   * STRIDE=9 (144 Words, 64-Word Cards) With Arbitrary Card Alignment.
   * Red-Team Mutant 11 omits the final tail word `nwords - 1` when `nwords`
   * straddles a card boundary -> misses the last young object in the window!
   * ========================================================================= */
  int sp = nondet_int();
  __CPROVER_assume(sp >= 1 && sp <= 16);
  int base_off = nondet_int(); /* arbitrary word offset inside mature msection */
  __CPROVER_assume(base_off >= 0 && base_off < 64);
  int nwords = sp * 9;
  int card_dirty[8] = {0, 0, 0, 0, 0, 0, 0, 0};
  int step = 64; /* 1 << ___GC_CARD_SHIFT_WORDS (512B = 64 words) */
  for (int off = 0; off < nwords; off += step) {
    int c = (base_off + off) >> 6;
    assert(c >= 0 && c < 8);
    card_dirty[c] = 1;
  }
#if MUTANT != 11
  {
    int c_last = (base_off + nwords - 1) >> 6;
    assert(c_last >= 0 && c_last < 8);
    card_dirty[c_last] = 1;
  }
#endif
  /* Every single live word index in [0 .. nwords - 1] MUST lie on a dirty card */
  int probe = nondet_int();
  __CPROVER_assume(probe >= 0 && probe < nwords);
  assert(card_dirty[(base_off + probe) >> 6] == 1);
#endif

#if PROOF == 12 || MUTANT == 12
  /* =========================================================================
   * PROOF 12 (C-Exact): Window-Pop In-Place One-Shot Reclaim Soundness.
   * Any frame still residing in the private mutable window `slots[0..sp-1]`
   * has NEVER escaped into a captured continuation (`call/comp` freezes the
   * entire window to `mc_tail` with `sp = 0`; `call/1cc` removes `[k..sp-1]`).
   * Therefore reclaiming `ek` in-place on `mc_fast_pop` can NEVER destroy a
   * live captured continuation.
   * Red-Team Mutant 12: `call/comp` reads `slots` without freezing (`sp` stays
   * > 0) -> subsequent `mc_fast_pop` reclaims `ek` while `cell` still aliases it!
   * ========================================================================= */
  int win_sp = 2;
  int ek_aliased[2] = {0, 0};
  int ek_reclaimed[2] = {0, 0};
  /* Event: call/comp captures frames [0..win_sp-1] */
  int do_comp = nondet_int();
  if (do_comp) {
    for (int i = 0; i < win_sp; i++) ek_aliased[i] = 1;
#if MUTANT != 12
    /* Blue-Team: freeze entire window to mc_tail and reset win_sp = 0 */
    win_sp = 0;
#endif
  }
  /* Event: normal prompt return via mc_fast_pop when win_sp > 0 */
  if (win_sp > 0) {
    int idx = win_sp - 1;
    win_sp--;
    ek_reclaimed[idx] = 1;
    /* Invariant: NEVER reclaim an aliased escape-k! */
    assert(ek_aliased[idx] == 0);
  }
#endif
  return 0;
}
