QUINT ?= quint
CBMC ?= cbmc
TMPDIR ?= /tmp

.PHONY: verify verify-quint verify-cbmc verify-mutants

verify: verify-quint verify-cbmc verify-mutants
	@echo "[ALL-PASS] Official Gambit SMP formal verification gate succeeded."

verify-quint:
	@echo "=== [POS] Quint: smp_foundation_contract ==="
	$(QUINT) verify --invariant=inv_all --max-steps=12 quint/smp_foundation_contract.qnt

verify-cbmc:
	@echo "=== [POS] CBMC: smp_foundation_cbmc ==="
	$(CBMC) --signed-overflow-check --pointer-check --bounds-check --pointer-overflow-check cbmc/smp_foundation_cbmc.c

verify-mutants:
	@echo "=== [NEG 1] CBMC mutant: signed FAA overflow UB ==="
	@if $(CBMC) -DMUTANT_SIGNED_FAA --signed-overflow-check cbmc/smp_foundation_cbmc.c >/dev/null 2>&1; then \
	  echo "FAIL: MUTANT_SIGNED_FAA escaped!"; exit 1; \
	else echo "PASS [NEG-CAUGHT]: MUTANT_SIGNED_FAA"; fi
	@echo "=== [NEG 2] CBMC mutant: unguarded NULL pstate detach ==="
	@if $(CBMC) -DMUTANT_NULL_PSTATE --pointer-check cbmc/smp_foundation_cbmc.c >/dev/null 2>&1; then \
	  echo "FAIL: MUTANT_NULL_PSTATE escaped!"; exit 1; \
	else echo "PASS [NEG-CAUGHT]: MUTANT_NULL_PSTATE"; fi
	@echo "=== [NEG 3] Quint mutant: uncoupled --enable-smp configuration ==="
	@sed 's/val tv = (m == "enable") or (s == "enable" and m == "default")/val tv = (m == "enable")/' \
	  quint/smp_foundation_contract.qnt > $(TMPDIR)/mut_smp_cfg.qnt
	@if $(QUINT) verify --invariant=inv_all --max-steps=4 $(TMPDIR)/mut_smp_cfg.qnt >/dev/null 2>&1; then \
	  rm -f $(TMPDIR)/mut_smp_cfg.qnt; echo "FAIL: uncoupled configure mutant escaped!"; exit 1; \
	else rm -f $(TMPDIR)/mut_smp_cfg.qnt; echo "PASS [NEG-CAUGHT]: uncoupled --enable-smp"; fi
	@echo "=== [NEG 4] Quint mutant: non-atomic debug_settings lost update ==="
	@sed 's/val ok = (dbg_settings == t1_read)/val ok = true/' \
	  quint/smp_foundation_contract.qnt > $(TMPDIR)/mut_smp_dbg.qnt
	@if $(QUINT) verify --invariant=inv_all --max-steps=6 $(TMPDIR)/mut_smp_dbg.qnt >/dev/null 2>&1; then \
	  rm -f $(TMPDIR)/mut_smp_dbg.qnt; echo "FAIL: lost-update mutant escaped!"; exit 1; \
	else rm -f $(TMPDIR)/mut_smp_dbg.qnt; echo "PASS [NEG-CAUGHT]: non-atomic debug_settings"; fi
