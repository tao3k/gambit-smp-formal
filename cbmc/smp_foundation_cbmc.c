#include <assert.h>
#include <limits.h>
#include <stddef.h>
#include <stdint.h>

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
  /* 1. Emulated FAA wraparound check */
  ___WORD w = INTPTR_MAX;
  ___WORD prev = emulated_faa(&w, 1);
  assert(prev == INTPTR_MAX);
  assert(w == INTPTR_MIN);

  /* 2. Thread detach NULL pstate check */
  pstate_t valid_ps = { NULL, 1 };
  thread_set_pstate(&valid_ps);
  assert(tls_ps == &valid_ps && valid_ps.pstate_binding == &valid_ps);
  thread_set_pstate(NULL);
  assert(tls_ps == NULL);

  /* 3. Signed stack offset check (unsigned index 1 must negate to -1, not SIZE_MAX) */
  ___WORD stack[4] = { 10, 20, 30, 40 };
  ___WORD *fp = &stack[3];
  size_t fpo = 1;
#ifdef MUTANT_UNSIGNED_STK
  ___WORD v = fp[-(fpo)]; /* unsigned wraparound -> out-of-bounds */
#else
  ___WORD v = fp[-(___SSIZE_T)(fpo)];
#endif
  assert(v == 30);
  return 0;
}
