/*
 * Shared deadlock watchdog and sequential JSON AttackTrace stepper for
 * Gambit SMP C concurrency tests (tests/conc).
 *
 * Compatible with C99, C11, C++11, GCC, Clang, MINGW64, and MSVC under
 * -Wall -Wextra -Werror.
 */
#ifndef GAMBIT_TESTS_CONC_ATTACK_REPLAY_COMMON_H
#define GAMBIT_TESTS_CONC_ATTACK_REPLAY_COMMON_H

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if !defined(_WIN32)
#include <unistd.h>
#endif

static inline void conc_install_deadlock_watchdog(unsigned int seconds) {
#if !defined(_WIN32)
  (void)alarm(seconds);
#else
  (void)seconds;
#endif
}

static inline int conc_read_trace_file(const char *path, char **out_buf) {
  FILE *f;
  long sz;
  char *buf;
  size_t nread;

  *out_buf = NULL;
  if (!path || path[0] == '\0')
    return 2;
  f = fopen(path, "rb");
  if (!f) {
    fprintf(stderr, "cannot open attack trace JSON: %s\n", path);
    return 2;
  }
  if (fseek(f, 0, SEEK_END) != 0) {
    fclose(f);
    return 2;
  }
  sz = ftell(f);
  if (sz <= 0 || sz > 1048576 || fseek(f, 0, SEEK_SET) != 0) {
    fclose(f);
    return 2;
  }
  buf = (char *)malloc((size_t)sz + 1u);
  if (!buf) {
    fclose(f);
    return 2;
  }
  nread = fread(buf, 1u, (size_t)sz, f);
  fclose(f);
  buf[nread] = '\0';

  if (strstr(buf, "\"initial\"") == NULL || strstr(buf, "\"steps\"") == NULL) {
    fprintf(stderr, "malformed attack trace JSON (missing initial/steps): %s\n", path);
    free(buf);
    return 2;
  }
  *out_buf = buf;
  return 0;
}

/*
 * Advance `*cursor` to the next `"action": "<name>"` inside `"steps"`.
 * Returns 1 if an action was extracted into `act_buf`, 0 at end of steps.
 */
static inline int conc_next_step_action(
    const char **cursor,
    char *act_buf,
    size_t act_cap) {
  const char *p;
  const char *q;
  size_t len;

  if (!cursor || !*cursor || !act_buf || act_cap < 2u)
    return 0;
  p = strstr(*cursor, "\"action\"");
  if (!p)
    return 0;
  p += 8;
  while (*p == ' ' || *p == '\t' || *p == '\r' || *p == '\n' || *p == ':')
    p++;
  if (*p != '"')
    return 0;
  p++;
  q = strchr(p, '"');
  if (!q)
    return 0;
  len = (size_t)(q - p);
  if (len >= act_cap)
    len = act_cap - 1u;
  memcpy(act_buf, p, len);
  act_buf[len] = '\0';
  *cursor = q + 1;
  return 1;
}

/*
 * Whitespace-tolerant JSON boolean check: returns 1 if `"<key>": true` or
 * `"<key>":true` appears anywhere in `buf`.
 */
static inline int conc_trace_expects_true(const char *buf, const char *key) {
  char pat[96];
  const char *p;
  size_t klen;

  if (!buf || !key)
    return 0;
  klen = strlen(key);
  if (klen + 3u > sizeof(pat))
    return 0;
  pat[0] = '"';
  memcpy(pat + 1, key, klen);
  pat[1 + klen] = '"';
  pat[2 + klen] = '\0';

  p = buf;
  while ((p = strstr(p, pat)) != NULL) {
    p += klen + 2u;
    while (*p == ' ' || *p == '\t' || *p == '\r' || *p == '\n' || *p == ':')
      p++;
    if (strncmp(p, "true", 4u) == 0)
      return 1;
  }
  return 0;
}

#endif /* GAMBIT_TESTS_CONC_ATTACK_REPLAY_COMMON_H */
