/*
 * CBMC Bounded Model Checking Harness for Program P36 (Stage M84 / Phase C137):
 * Native (gambit effect) compile-time inline slot/atomic macros, 3-way cached
 * %eh-trampoline-fast?, zero-closure direct scoped top-level tail handler &
 * tail capability ('unwind-guard with escape-k=#f, tag=entry-dw), empty-prefix
 * multi-shot resume bypass, and inline unfrozen generator pframe reuse.
 *
 * Positive check: cbmc --unwind 8 --unwinding-assertions <file>  (0 failed)
 * Negative mutants: -DMUTANT=1..6 (each MUST fail with rc=10)
 */

#include <assert.h>
#include <stdbool.h>
#include <stdint.h>

#ifndef MUTANT
#define MUTANT 0
#endif

extern int nondet_int(void);
extern bool nondet_bool(void);

enum {
  EH_NONE = 0,
  EH_OUTER_ESCAPING = 1,
  EH_OUTER_CONTINUABLE = 2,
  EH_USER_INNER = 3,
  EH_TRAMP_ESCAPING = 10,
  EH_TRAMP_CONTINUABLE = 11,
  EH_TRAMP_FOREIGN = 12
};

static bool is_trampoline_gt(int eh) {
  return eh >= 10;
}

static bool is_escaping_eh(int eh) {
  return eh == EH_OUTER_ESCAPING || eh == EH_USER_INNER;
}

static int tramp_prev(int eh) {
  if (eh == EH_TRAMP_ESCAPING) return EH_OUTER_ESCAPING;
  if (eh == EH_TRAMP_CONTINUABLE) return EH_OUTER_CONTINUABLE;
  if (eh == EH_TRAMP_FOREIGN) return EH_OUTER_ESCAPING;
  return EH_NONE;
}

typedef struct {
  int kind;          /* 1=prompt, 2=unwind-guard */
  int tag;           /* entry-dw for unwind-guard */
  bool frozen;
  int escape_k;      /* 0 (#f) for unwind-guard */
  int saved_handlers;
  int eh_scope;
  bool has_cap_hook;
} mc_frame_t;

typedef struct {
  int eh_tramp_proc;
  int eh_outer_proc;
  int mc_len;
  mc_frame_t mc[4];
  int handlers_depth;
} tc_state_t;

/* 3-way cached %eh-trampoline-fast? */
static bool eh_trampoline_fast(const tc_state_t *st, int eh) {
#if MUTANT == 1
  /* Buggy mutant: omits tp != 0 guard, misclassifying EH_NONE on cold cache */
  if (eh == st->eh_tramp_proc) return true;
#else
  if (st->eh_tramp_proc != EH_NONE && eh == st->eh_tramp_proc) return true;
#endif
  if (st->eh_outer_proc != EH_NONE && eh == st->eh_outer_proc) return false;
  return is_trampoline_gt(eh);
}

static void check_trampoline_fast_exact(void) {
  tc_state_t st = {0};
  int cache_mode = nondet_int();
  if (cache_mode == 0) {
    st.eh_tramp_proc = EH_NONE;
    st.eh_outer_proc = EH_NONE;
  } else if (cache_mode == 1) {
    st.eh_tramp_proc = EH_TRAMP_ESCAPING;
    st.eh_outer_proc = EH_OUTER_ESCAPING;
  } else {
    st.eh_tramp_proc = EH_TRAMP_CONTINUABLE;
    st.eh_outer_proc = EH_OUTER_CONTINUABLE;
  }

  int candidates[7] = {
    EH_NONE, EH_OUTER_ESCAPING, EH_OUTER_CONTINUABLE, EH_USER_INNER,
    EH_TRAMP_ESCAPING, EH_TRAMP_CONTINUABLE, EH_TRAMP_FOREIGN
  };
  for (int i = 0; i < 7; i++) {
    int eh = candidates[i];
    assert(eh_trampoline_fast(&st, eh) == is_trampoline_gt(eh));
  }
}

static void check_direct_tail_guard_and_cap(void) {
  tc_state_t st = {0};
  int outer_eh = nondet_bool() ? EH_OUTER_ESCAPING : EH_OUTER_CONTINUABLE;
  int outer_dw = nondet_bool() ? 0 : 1;
  bool has_outer_mc = nondet_bool();
  bool is_cap = nondet_bool();
  bool has_inner_dw = nondet_bool();

  st.handlers_depth = 1;
  if (has_outer_mc) {
    st.mc_len = 1;
    st.mc[0] = (mc_frame_t){1, 99, true, 1, 0, EH_NONE, false};
  }
  int saved_mc_len = st.mc_len;
  int saved_handlers = st.handlers_depth;

  int cur_eh = outer_eh;
  int cur_dw = outer_dw;
  bool cap_live = false;
  int cap_owner = 1;

  bool is_tramp = eh_trampoline_fast(&st, cur_eh);
#if MUTANT == 3
  /* Buggy mutant: skips (null? (%st-mc st)) guard before installing direct tdenv */
  bool can_direct = !is_tramp;
#else
  bool can_direct = !is_tramp && (st.mc_len == 0);
#endif

  int tramp = (outer_eh == EH_OUTER_ESCAPING) ? EH_TRAMP_ESCAPING : EH_TRAMP_CONTINUABLE;

  if (can_direct) {
    /* Must NEVER overwrite an existing outer mc stack under a foreign user EH */
    assert(saved_mc_len == 0);
    st.eh_tramp_proc = tramp;
    st.eh_outer_proc = cur_eh;
    cur_eh = tramp;
    mc_frame_t gf = {
      .kind = 2,
#if MUTANT == 2
      /* Buggy mutant: stores entry_dw in escape_k instead of tag */
      .tag = 0,
      .escape_k = cur_dw + 1,
#else
      .tag = cur_dw,
      .escape_k = 0,
#endif
      .frozen = true,
      .saved_handlers = saved_handlers,
      .eh_scope = tramp,
      .has_cap_hook = is_cap
    };
    st.mc[st.mc_len++] = gf;
    /* Cross-library ABI: unwind-guard MUST have escape_k == 0 (#f) and tag == entry_dw */
    assert(st.mc[st.mc_len - 1].escape_k == 0);
    assert(st.mc[st.mc_len - 1].tag == outer_dw);
  } else if (is_cap) {
    mc_frame_t gf = {2, 0, true, 0, saved_handlers, EH_NONE, true};
    st.mc[st.mc_len++] = gf;
  }

  if (is_cap) {
    cap_live = true;
    cap_owner = 1;
  } else {
    st.handlers_depth++;
  }

  if (has_inner_dw) {
    cur_dw++;
  }

  int event = nondet_int();
  if (event == 0) {
    /* Normal return after inner dynamic-wind unwinds */
    cur_dw = outer_dw;
    if (can_direct) cur_eh = outer_eh;
    if (can_direct || is_cap) st.mc_len--;
    if (is_cap) cap_live = false;
    else st.handlers_depth--;

    assert(cur_eh == outer_eh);
    assert(st.mc_len == saved_mc_len);
    assert(st.handlers_depth == saved_handlers);
    assert(!cap_live);
  } else if (event == 1 && outer_eh == EH_OUTER_ESCAPING) {
    /* Escaping exception: inner dynamic-wind after-thunks MUST see active scope */
#if MUTANT == 4
    /* Buggy mutant: tears down cap/handlers BEFORE running inner dynamic-wind after-thunks */
    cap_live = false;
    st.handlers_depth = saved_handlers;
#endif
    if (has_inner_dw) {
      if (is_cap) {
        assert(cap_live);
      } else {
        assert(st.handlers_depth == saved_handlers + 1);
      }
      cur_dw = outer_dw;
    }
    /* Now unwind guard tears down state and delegates to outer escaping catcher */
    if (can_direct) {
      assert(tramp_prev(cur_eh) == EH_OUTER_ESCAPING);
      assert(is_escaping_eh(tramp_prev(cur_eh)));
      cur_eh = outer_eh;
    }
    if (can_direct || is_cap) st.mc_len--;
    st.handlers_depth = saved_handlers;
    cap_live = false;

    assert(st.mc_len == saved_mc_len);
    assert(st.handlers_depth == saved_handlers);
    assert(!cap_live);
  } else if (event == 2 && outer_eh == EH_OUTER_CONTINUABLE) {
    /* Continuable exception: pop during outer handler, then restore on return */
    int pre_mc_len = st.mc_len;
    int pre_handlers = st.handlers_depth;

    /* During outer continuable handler */
    if (can_direct || is_cap) st.mc_len--;
    st.handlers_depth = saved_handlers;
    cap_live = false;

    assert(st.mc_len == saved_mc_len);
    assert(!cap_live);

    /* Outer continuable handler returns -> restore mc, handlers, and cap hook */
    st.mc_len = pre_mc_len;
    st.handlers_depth = pre_handlers;
    int migrated_owner = nondet_bool() ? 1 : 2;
#if MUTANT == 5
    /* Buggy mutant: forgets to run (unwind-hook 'restore) on continuable return */
    (void)migrated_owner;
#else
    if (is_cap) {
      cap_owner = migrated_owner;
      cap_live = true;
    }
#endif
    if (is_cap) {
      assert(cap_live);
      assert(cap_owner == migrated_owner);
    }
    assert(st.mc_len == pre_mc_len);
    assert(st.handlers_depth == pre_handlers);
  }
}

static void check_gen_pframe_inline_reuse(void) {
  bool pf_frozen = nondet_bool();
  int orig_escape_k = 42;
  int pf_escape_k = orig_escape_k;
  int new_k = 99;
  int active_escape_k = 0;

#if MUTANT == 6
  /* Buggy mutant: skips !pf_frozen guard and mutates frozen multi-shot pframe */
  pf_escape_k = new_k;
  active_escape_k = pf_escape_k;
#else
  if (!pf_frozen) {
    pf_escape_k = new_k;
    active_escape_k = pf_escape_k;
  } else {
    /* Allocate fresh COW frame without touching frozen pf */
    active_escape_k = new_k;
  }
#endif

  assert(active_escape_k == new_k);
  if (pf_frozen) {
    assert(pf_escape_k == orig_escape_k);
  }
}

int main(void) {
  check_trampoline_fast_exact();
  check_direct_tail_guard_and_cap();
  check_gen_pframe_inline_reuse();
  return 0;
}
