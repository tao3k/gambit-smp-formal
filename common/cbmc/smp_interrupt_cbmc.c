#include <assert.h>
#include <stdint.h>
#include <stddef.h>

extern uint32_t nondet_uint32(void);
extern int nondet_int(void);

/* Bounded C-level verification of:
 *   1. Intrusive high-level interrupt queue pop-with-detach + reroute disjointness (up to 8 nodes)
 *   2. ___INTR_OTHER re-arm predicate whenever remaining queue is non-empty
 *   3. Unsigned wrap-safe ticketlock ticket counter arithmetic across UINT32_MAX
 */

#define MAX_INTR 8

typedef struct {
  int next;   /* 0 = ___NUL, 1..MAX_INTR = node index */
  int target; /* target thread id: 1 or 2 */
} intr_node_t;

typedef struct {
  int head;
  int tail;
} intr_queue_t;

static int pop_high_level_intr(intr_node_t *nodes, intr_queue_t *q, int *intr_other_flag) {
  int intr = q->head;
  if (intr == 0)
    return 0;
  int next = nodes[intr].next;
  q->head = next;
  if (next == 0)
    q->tail = 0;
#ifndef MUTANT_INTR_NO_DETACH
  nodes[intr].next = 0; /* detach popped node from processor queue */
#endif
#ifndef MUTANT_INTR_NO_REARM
  *intr_other_flag = (next != 0) ? 1 : 0;
#else
  *intr_other_flag = 0;
#endif
  return intr;
}

static void append_thread_intr(intr_node_t *nodes, intr_queue_t *tq, int intr) {
  if (tq->tail == 0) {
    tq->head = intr;
    tq->tail = intr;
  } else {
    nodes[tq->tail].next = intr;
    tq->tail = intr;
  }
}

int main(void) {
  /* 1 & 2. Symbolic queue length n in 2..MAX_INTR with alternating T1/T2 targets */
  int n = nondet_int();
  __CPROVER_assume(n >= 2 && n <= MAX_INTR);

  intr_node_t nodes[MAX_INTR + 1];
  int exec_count[MAX_INTR + 1];
  for (int i = 0; i <= MAX_INTR; i++) {
    nodes[i].next = 0;
    nodes[i].target = 0;
    exec_count[i] = 0;
  }
  for (int i = 1; i <= n; i++) {
    nodes[i].next = (i < n) ? (i + 1) : 0;
    nodes[i].target = (i % 2 == 1) ? 1 : 2;
  }

  intr_queue_t pq = { 1, n };
  intr_queue_t t1q = { 0, 0 };
  int intr_other_flag = 1;

  /* Processor pops node 1 (for T1), checks INTR_OTHER re-arm, and reroutes node 1 to T1 */
  int popped = pop_high_level_intr(nodes, &pq, &intr_other_flag);
  assert(popped == 1);
  assert(pq.head == 2);
  /* Remaining queue is non-empty (n >= 2), so INTR_OTHER must stay armed */
  assert(intr_other_flag == 1);

  append_thread_intr(nodes, &t1q, popped);

  /* T1 drains its own queue; must never execute a node targeting T2 or exceed 1 delivery */
  int steps = 0;
  while (t1q.head != 0 && steps < MAX_INTR) {
    int cur = t1q.head;
    t1q.head = nodes[cur].next;
    if (t1q.head == 0) t1q.tail = 0;
    nodes[cur].next = 0;
    assert(nodes[cur].target == 1);
    exec_count[cur]++;
    steps++;
  }
  assert(t1q.head == 0);

  /* Processor drains remaining processor queue */
  steps = 0;
  while (pq.head != 0 && steps < MAX_INTR) {
    int cur = pop_high_level_intr(nodes, &pq, &intr_other_flag);
    exec_count[cur]++;
    steps++;
  }
  assert(pq.head == 0);
  assert(intr_other_flag == 0);

  /* Every interrupt 1..n must be delivered strictly once */
  for (int i = 1; i <= n; i++)
    assert(exec_count[i] == 1);

  /* 3. Unsigned wrap-safe ticketlock FAA arithmetic across UINT32_MAX */
  uint32_t cur_ticket = nondet_uint32();
#ifdef MUTANT_SIGNED_TICKET
  int32_t st = (int32_t)cur_ticket;
  int32_t next_st = st + 1; /* signed overflow UB at INT32_MAX */
  (void)next_st;
#else
  uint32_t next_ticket = cur_ticket + 1u;
  assert((uint32_t)(next_ticket - cur_ticket) == 1u);
#endif

  /* 4. Procedural interrupt callback error: single unlock & INTR_OTHER re-arm */
  int proc_mut = 1; /* locked */
  int proc_err = 0;
  int proc_intr_other = 0; /* ack before drain */
  int proc_q = (int)(nondet_uint32() % 4u) + 1;
  while (proc_q > 0) {
    proc_q--;
    proc_mut--; /* unlock before callback */
    assert(proc_mut == 0);
    proc_err = -1;
#ifdef MUTANT_PROC_DOUBLE_UNLOCK
    break; /* falls through to second unlock! */
#else
    proc_intr_other = 1; /* re-arm for remaining requests */
    goto proc_done;
#endif
  }
  proc_mut--; /* final unlock */
  assert(proc_mut == 0);
proc_done:
  assert(proc_err == -1);
  assert(proc_intr_other == 1);

  /* 5. Broadcast ___INTR_TERMINATE exit-latch & threadless idle processor mutex safety:
   *    Processor 0 runs a valid thread (&t0); Processor 1 is idle (current_thread == NULL).
   *    Nondeterministic arrival order races on exiting_box CAS; idle processor must NEVER
   *    dereference current_thread (caught by CBMC --pointer-check under mutant). */
  int t0_lock_count = 0;
  int *proc_thread[2] = { &t0_lock_count, NULL };
  int exiting_box = 0;
  int exit_mutex_anon = 0;
  int winner_first = nondet_int() & 1;

  for (int step = 0; step < 2; step++) {
    int p = (step == 0) ? winner_first : (1 - winner_first);
    int *cur_thr = proc_thread[p];
    if (exiting_box == 0) {
      /* CAS winner enters exit cleanup */
      exiting_box = p + 1;
      if (cur_thr != NULL) {
        (*cur_thr)++;
      } else {
        /* ##mutex-lock! anonymous lock path when (macro-current-thread) == #f */
        exit_mutex_anon = 1;
      }
    } else {
      /* CAS loser */
#ifdef MUTANT_IDLE_TERM_LOCKS_NULL_THREAD
      /* Pre-fix bug: unconditional (##mutex-lock! mut) dereferences NULL thread */
      (*cur_thr)++;
#else
      if (cur_thr != NULL) {
        (*cur_thr)++;
      }
      /* Threadless idle CAS loser returns immediately to idle loop for OP_VM_RESIZE */
#endif
    }
  }
  assert(exiting_box == 1 || exiting_box == 2);
  assert(t0_lock_count == 1);
  if (exiting_box == 2) {
    assert(exit_mutex_anon == 1);
  }
  return 0;
}
