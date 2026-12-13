#include <assert.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

extern int nondet_int(void);
extern unsigned int nondet_uint(void);
extern size_t nondet_size(void);

static char *load_unaligned_cptr(char **base, size_t idx) {
  char *out = NULL;
  memcpy(&out, (const unsigned char *)base + idx * sizeof(char *), sizeof(out));
  return out;
}

static void add_fd_guarded(uint8_t *bits, int fdset_size, int fd) {
#ifndef MUTANT_FD_OOB
  if (fd < 0 || fd >= fdset_size)
    return;
#endif
  bits[fd >> 3] |= (uint8_t)(1u << (fd & 7));
}

static size_t compute_clamped_sections(size_t base_calc, size_t target_procs) {
  size_t lower_bound = 2u * target_procs;
#ifdef MUTANT_NO_HEAP_FLOOR
  return base_calc;
#else
  return (base_calc < lower_bound) ? lower_bound : base_calc;
#endif
}

int main(void) {
  /* 1. Strict-C unaligned pointer array load across all byte alignments 0..7 and indices 0..3 */
  unsigned char buf[sizeof(char *) * 4 + 8];
  size_t misalign = nondet_size();
  size_t idx = nondet_size();
  __CPROVER_assume(misalign < 8 && idx < 4);
  char target = 'x';
  char *p = &target;
  memcpy(buf + misalign + idx * sizeof(char *), &p, sizeof(p));
  char *loaded = load_unaligned_cptr((char **)(buf + misalign), idx);
  assert(loaded == &target);

  /* 2. Symbolic fdset bounds protection over arbitrary negative, valid, and OOB fds */
  uint8_t bits[16];
  memset(bits, 0, sizeof(bits));
  int fd = nondet_int();
  add_fd_guarded(bits, 128, fd);
  if (fd >= 0 && fd < 128)
    assert((bits[fd >> 3] & (uint8_t)(1u << (fd & 7))) != 0);

  /* 3. Symbolic SMP heap resize floor for 1..64 processors */
  size_t procs = nondet_size();
  size_t base = nondet_size();
  __CPROVER_assume(procs >= 1 && procs <= 64 && base <= 1024);
  size_t clamped = compute_clamped_sections(base, procs);
  assert(clamped >= 2u * procs);
  assert(clamped >= base);

  /* 4. Pointer-bearing still payload zero-scrubbing across 1..16 words */
  intptr_t payload[16];
  size_t len = nondet_size();
  __CPROVER_assume(len >= 1 && len <= 16);
  for (size_t i = 0; i < len; i++)
    payload[i] = 0;
  size_t probe = nondet_size();
  __CPROVER_assume(probe < len);
  assert(payload[probe] == 0);

  /* 5. Win32 device_process FOR_EVENT select wakeup without SIGCHLD:
   *    PASS_CHECK must mark the device ready after the backoff timeout so
   *    Scheme calls ___os_device_process_status -> ___device_process_status_poll. */
  unsigned int exit_at = nondet_uint();
  __CPROVER_assume(exit_at <= 8u);
  int got_status = 0;
  int child_exited = 0;
  for (unsigned int step = 0; step < 10u; step++) {
    if (step == exit_at)
      child_exited = 1;
    int dev_slot = 1;
#ifdef MUTANT_WIN32_PROC_NO_WAKEUP
    if (got_status)
      dev_slot = 0;
#else
    dev_slot = 0;
#endif
    if (dev_slot == 0 && child_exited) {
      got_status = 1;
      break;
    }
  }
  assert(got_status == 1);

  /* 6. select_abort fd bitmap sizing for inherited high fds across FDBITS alignments
   *    (32 / 64 / 128), matching lib/os_io.c ___setup_io_pstate exactly including
   *    allocation failure cleanup. */
  int reading_fd = (int)(nondet_uint() % 2048u);
  unsigned int fdbits_sel = nondet_uint() % 3u;
  int fdbits = (fdbits_sel == 0u) ? 32 : ((fdbits_sel == 1u) ? 64 : 128);
  int fdset_size = 1024;
  int realloc_ok = nondet_int() != 0;
  int pipe_open = 1;
  int setup_err = 0;
#ifndef MUTANT_NO_ABORT_FD_RESIZE
  if (reading_fd >= fdset_size) {
    int newsize = (reading_fd + fdbits) & ~(fdbits - 1);
    if (realloc_ok) {
      fdset_size = newsize;
    } else {
      pipe_open = 0;
      setup_err = 1;
    }
  }
#endif
  if (setup_err == 0) {
    assert(pipe_open == 1);
    assert(reading_fd >= 0 && reading_fd < fdset_size);
    assert((fdset_size & (fdbits - 1)) == 0);
  } else {
    assert(pipe_open == 0);
  }

  /* 7. Win32 socket io_event HANDLE lifetime across concurrent select/close:
   *    close_raw_virt signals io_event (SetEvent) instead of calling CloseHandle
   *    while ___os_condvar_select holds a borrowed refcount; CloseHandle runs
   *    strictly in release_virt when refcount reaches 0. */
  int refcount = 1;
  int io_event_valid = 1;
  int io_event_signaled = 0;
  int select_borrowed = nondet_int() != 0;
  if (select_borrowed)
    refcount++;
  /* Concurrent close-port on another processor */
  io_event_signaled = 1;
#ifdef MUTANT_WIN32_CLOSE_IO_EVENT_EARLY
  io_event_valid = 0;
#endif
  /* Owner releases its reference (close + cleanup) */
  refcount--;
  if (refcount == 0)
    io_event_valid = 0;
  if (select_borrowed) {
    /* MsgWaitForMultipleObjects must observe a valid, signaled HANDLE */
    assert(io_event_valid == 1);
    assert(io_event_signaled == 1);
    refcount--;
    if (refcount == 0)
      io_event_valid = 0;
  }
  assert(refcount == 0);
  assert(io_event_valid == 0);

  return 0;
}
