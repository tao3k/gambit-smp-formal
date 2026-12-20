/* Direct-source CBMC verification of production
 * `lib/_mem/generational-minor-order.inc` (`gc_reorder_young_tail_before_stacks`).
 *
 * Proves bounded exhaustive correctness across ALL nondeterministic section
 * role-8 (full-span Eden from-space) placements and virgin-rotation positions:
 *   1. Doubly-linked list symmetry & length preservation.
 *   2. Mature prefix untouched.
 *   3. Stack assignment window [0..np-1] NEVER overlaps a gc_role == 8 section
 *      when at least np non-role-8 young sections exist.
 *   4. All gc_role == 8 sections are contiguously quarantined at the very tail
 *      starting at `quar_head`.
 *
 * Mutants:
 *   -DMUTANT_SKIP_QUARANTINE_BEFORE_STACK : skips reordering before assigning stacks.
 *   -DMUTANT_DROP_PREV_BACKLINK           : corrupts head->prev symmetry. */

#include <assert.h>
#include <stddef.h>
#include <stdint.h>

extern int nondet_int(void);
extern unsigned char nondet_uchar(void);
extern void __CPROVER_assume(int);

#define ___P(ansi,kr) ansi
typedef int ___BOOL;
typedef intptr_t ___WORD;

typedef struct ___msect {
  int index;
  int pos;
  struct ___msect *prev;
  struct ___msect *next;
  unsigned char gc_gen;
  unsigned char gc_role;
  unsigned char gc_flags;
} ___msection;

typedef struct ___msects {
  int nb_sections;
  int max_nb_sections;
  ___msection *head;
  ___msection *tail;
} ___msections;

#include "../../../../../.data/worktrees/gambit-modern-design/lib/_mem/generational-minor-order.inc"

int main(void) {
  enum { M = 1, Y = 5, N = M + Y };
  ___msection secs[N];
  ___msections ms;
  ms.nb_sections = N;
  ms.max_nb_sections = N;

  int qcnt = 0;
  for (int i = 0; i < N; i++) {
    secs[i].index = i;
    secs[i].pos = i;
    secs[i].prev = (i > 0) ? &secs[i - 1] : NULL;
    secs[i].next = (i + 1 < N) ? &secs[i + 1] : NULL;
    secs[i].gc_flags = 0;
    if (i < M) {
      secs[i].gc_gen = 1;
      secs[i].gc_role = 1;
    } else {
      unsigned char is_r8 = nondet_uchar() & 1u;
      secs[i].gc_gen = 0;
      secs[i].gc_role = is_r8 ? 8 : 0;
      if (is_r8) qcnt++;
    }
  }
  ms.head = &secs[0];
  ms.tail = &secs[N - 1];

  int np = nondet_int();
  __CPROVER_assume(np >= 1 && np <= 2);
  __CPROVER_assume(Y - qcnt >= np);

  int oa = nondet_int();
  __CPROVER_assume(oa >= 0 && oa < Y);

  ___msection *yh = &secs[M];
  unsigned char needs_sweep = 0;
  ___msection *quar_head = NULL;

#ifdef MUTANT_SKIP_QUARANTINE_BEFORE_STACK
  ___msection *new_yh = yh;
#else
  ___msection *new_yh = gc_reorder_young_tail_before_stacks(
      &ms, yh, &secs[M + oa], qcnt, &needs_sweep, &quar_head);
#endif

#ifdef MUTANT_DROP_PREV_BACKLINK
  new_yh->prev = NULL;
#endif

  /* 1. List symmetry & exact length */
  assert(ms.head == &secs[0]);
  assert(ms.head->prev == NULL);
  assert(ms.tail->next == NULL);
  assert(ms.head->next == new_yh);
  assert(new_yh->prev == &secs[0]);

  int cnt = 0;
  ___msection *prev = NULL;
  for (___msection *c = ms.head; c != NULL && cnt <= N; c = c->next) {
    assert(c->prev == prev);
    prev = c;
    cnt++;
  }
  assert(cnt == N);
  assert(prev == ms.tail);

  /* 2. Stack assignment [0..np-1] NEVER lands on gc_role == 8 */
  ___msection *alloc = new_yh;
  for (int p = 0; p < np; p++) {
    assert(alloc != NULL);
    assert(alloc->gc_gen == 0);
    assert(alloc->gc_role != 8);
    alloc = alloc->next;
  }

  /* 3. All remaining non-role-8 precede all gc_role == 8 at the tail */
  int seen_quar = 0;
  int seen_r8 = 0;
  for (___msection *c = new_yh; c != NULL; c = c->next) {
    if (c->gc_role == 8) {
      if (!seen_quar) {
        seen_quar = 1;
        assert(c == quar_head);
      }
      seen_r8++;
    } else {
      assert(!seen_quar);
    }
  }
  assert(seen_r8 == qcnt);
  return 0;
}
