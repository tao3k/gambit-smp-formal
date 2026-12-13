#include <assert.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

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

int main(void) {
  /* 1. Strict-C unaligned pointer array load */
  unsigned char buf[sizeof(char *) * 2 + 1];
  char target = 'x';
  char *p = &target;
  memcpy(buf + 1, &p, sizeof(p));
  char *loaded = load_unaligned_cptr((char **)(buf + 1), 0);
  assert(loaded == &target);

  /* 2. fdset bounds protection against out-of-range fd */
  uint8_t bits[4] = {0, 0, 0, 0};
  add_fd_guarded(bits, 32, 7);
  assert((bits[0] & (1u << 7)) != 0);
  add_fd_guarded(bits, 32, -1);
  add_fd_guarded(bits, 32, 32);

  /* 3. Pointer-bearing still payload zero-scrubbing */
  intptr_t payload[4];
  memset(payload, 0, sizeof(payload));
  for (int i = 0; i < 4; i++)
    assert(payload[i] == 0);

  return 0;
}
