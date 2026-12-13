#include <assert.h>
#include <limits.h>
#include <stddef.h>
#include <stdint.h>

extern intptr_t nondet_intptr(void);
extern uint32_t nondet_uint32(void);
extern size_t nondet_size(void);
extern int nondet_int(void);

typedef intptr_t ___WORD;
typedef uintptr_t ___UWORD;
typedef ptrdiff_t ___SSIZE_T;

#ifdef MUTANT_SIGNED_FAA
___WORD emulated_faa(___WORD *ptr, ___WORD val) {
  ___WORD temp = *ptr;
  *ptr = temp + val; /* signed overflow UB */
  return temp;
}
#else
___WORD emulated_faa(___WORD *ptr, ___WORD val) {
  ___WORD temp = *ptr;
  *ptr = (___WORD)((___UWORD)temp + (___UWORD)val);
  return temp;
}
#endif

typedef struct { void *pstate_binding; int id; } pstate_t;
static pstate_t *tls_ps;

#ifdef MUTANT_NULL_PSTATE
void thread_set_pstate(pstate_t *ps) {
  ps->pstate_binding = ps; /* NULL deref on detach */
  tls_ps = ps;
}
#else
void thread_set_pstate(pstate_t *ps) {
  if (ps != NULL)
    ps->pstate_binding = ps;
  tls_ps = ps;
}
#endif

int main(void) {
  /* 1. Symbolic wrap-safe emulated FAA over arbitrary 64-bit signed inputs */
  ___WORD init_w = nondet_intptr();
  ___WORD delta = nondet_intptr();
  ___WORD w = init_w;
  ___WORD prev = emulated_faa(&w, delta);
  assert(prev == init_w);
  assert((___UWORD)w == (___UWORD)init_w + (___UWORD)delta);

  /* Explicit boundary witness: INTPTR_MAX + 1 wraps cleanly in unsigned domain */
  ___WORD max_w = INTPTR_MAX;
  ___WORD prev_max = emulated_faa(&max_w, 1);
  assert(prev_max == INTPTR_MAX);
  assert(max_w == INTPTR_MIN);

  /* 2. Symbolic thread attach/detach across 4 processors and NULL detach */
  pstate_t pool[4] = { {NULL, 0}, {NULL, 1}, {NULL, 2}, {NULL, 3} };
  int idx = nondet_int();
  __CPROVER_assume(idx >= -1 && idx < 4);
  pstate_t *ps = (idx < 0) ? NULL : &pool[idx];
  thread_set_pstate(ps);
  assert(tls_ps == ps);
  if (ps != NULL)
    assert(ps->pstate_binding == ps);
  thread_set_pstate(NULL);
  assert(tls_ps == NULL);

  /* 3. Symbolic signed stack offset indexing (32-bit unsigned fpo on 64-bit pointer) */
  ___WORD stack[16];
  for (int i = 0; i < 16; i++)
    stack[i] = (___WORD)(i * 10);
  size_t top = nondet_size();
  uint32_t fpo = nondet_uint32();
  __CPROVER_assume(top < 16 && fpo > 0 && fpo <= top);
  ___WORD *fp = &stack[top];
#ifdef MUTANT_UNSIGNED_STK
  ___WORD v = fp[-(fpo)]; /* 32-bit unsigned negate zero-extends to +0xFFFFFFFF -> OOB! */
#else
  ___WORD v = fp[-(___SSIZE_T)(fpo)];
#endif
  assert(v == (___WORD)((top - fpo) * 10));
  return 0;
}
