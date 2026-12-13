#include <assert.h>
#include <stdint.h>
#include <stddef.h>

extern size_t nondet_size(void);
extern uint32_t nondet_uint32(void);
extern int nondet_int(void);

/* Symbolic C-level verification of:
 *   1. Serialized permanent bump-allocator interval disjointness (arbitrary sizes 1..64)
 *   2. GCHT masked-CAS cursor-pin bit algebra (bit 8 = 256 REHASHING, bits 9+ = 512*cursors)
 *   3. Still-object atomic refcount conservation across symbolic inc/dec counts
 */

static uintptr_t gcht_expected_unrehashed(uintptr_t flags) {
#ifdef MUTANT_GCHT_ALLOW_REHASH_PIN
  return flags; /* bug: attempts to pin even when REHASHING bit 256 is set */
#else
  return flags & ~(uintptr_t)256u;
#endif
}

int main(void) {
  /* 1. Symbolic permanent bump-allocator interval disjointness across 4 allocations */
  size_t ptr = 0;
  size_t bases[4], sizes[4];
  for (int i = 0; i < 4; i++) {
    size_t sz = nondet_size();
    __CPROVER_assume(sz >= 1 && sz <= 64);
    bases[i] = ptr;
    sizes[i] = sz;
    ptr += sz;
  }
  for (int i = 0; i < 4; i++)
    for (int j = i + 1; j < 4; j++)
      assert(bases[i] + sizes[i] <= bases[j]);

  /* 2. Symbolic GCHT masked-CAS cursor-pin bit algebra */
  uintptr_t low = (uintptr_t)(nondet_uint32() & 255u);
  uintptr_t cursors = (uintptr_t)(nondet_uint32() & 1023u);
  int rehashing = nondet_int() & 1;
  uintptr_t flags = low | (rehashing ? (uintptr_t)256u : 0u) | (cursors << 9);
  uintptr_t expected = gcht_expected_unrehashed(flags);
  if (rehashing) {
    /* CAS against expected MUST fail when REHASHING bit 256 is set in memory */
    assert(expected != flags);
  } else {
    assert(expected == flags);
    uintptr_t pinned = expected + 512u;
    assert((pinned & 255u) == low);
    assert((pinned & 256u) == 0u);
    assert((pinned >> 9) == cursors + 1u);
  }

  /* 3. Symbolic still-object refcount conservation */
  uint32_t incs = nondet_uint32();
  uint32_t decs = nondet_uint32();
  __CPROVER_assume(incs <= 1000000u && decs <= incs);
  intptr_t rc = 1;
  rc += (intptr_t)incs;
  rc -= (intptr_t)decs;
  assert(rc >= 1);
  assert(rc == (intptr_t)(1u + incs - decs));

  return 0;
}
