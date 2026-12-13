QUINT ?= quint
CBMC ?= cbmc
TMPDIR ?= /tmp

.PHONY: verify verify-quint verify-cbmc verify-mutants

verify: verify-quint verify-cbmc verify-mutants
	@echo "[ALL-PASS] Official Gambit SMP formal verification gate succeeded."

verify-quint:
	@echo "=== [POS] Quint: smp_foundation_contract ==="
	$(QUINT) verify --invariant=inv_all --max-steps=12 quint/smp_foundation_contract.qnt
	@echo "=== [POS] Quint: thread_abandonment_lock_order ==="
	$(QUINT) verify --invariant=inv_all --max-steps=8 quint/thread_abandonment_lock_order.qnt
	@echo "=== [POS] Quint: scheduler_publication_contracts ==="
	$(QUINT) verify --invariant=inv_all --max-steps=10 quint/scheduler_publication_contracts.qnt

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
	@echo "=== [NEG 5] Quint mutant: thread-end holds thread lock into btq-abandon ==="
	@sed "s/t_holder' = t_holder,/t_holder' = t_holder.set(2, \"ender\"),/" \
	  quint/thread_abandonment_lock_order.qnt > $(TMPDIR)/mut_abandon_lock.qnt
	@if $(QUINT) verify --invariant=inv_all --max-steps=5 $(TMPDIR)/mut_abandon_lock.qnt >/dev/null 2>&1; then \
	  rm -f $(TMPDIR)/mut_abandon_lock.qnt; echo "FAIL: lock-order mutant escaped!"; exit 1; \
	else rm -f $(TMPDIR)/mut_abandon_lock.qnt; echo "PASS [NEG-CAUGHT]: thread->btq lock-order inversion"; fi
	@echo "=== [NEG 6] Quint mutant: unlocked tgroup enumeration self-loop ==="
	@sed 's/tgroup_lock'\'' = "enum",/tgroup_lock'\'' = "none",/' \
	  quint/scheduler_publication_contracts.qnt > $(TMPDIR)/mut_tgroup.qnt
	@if $(QUINT) verify --invariant=inv_all --max-steps=4 $(TMPDIR)/mut_tgroup.qnt >/dev/null 2>&1; then \
	  rm -f $(TMPDIR)/mut_tgroup.qnt; echo "FAIL: unlocked tgroup mutant escaped!"; exit 1; \
	else rm -f $(TMPDIR)/mut_tgroup.qnt; echo "PASS [NEG-CAUGHT]: unlocked tgroup self-loop"; fi
	@echo "=== [NEG 7] Quint mutant: unpinned cross-core C-return migration ==="
	@sed "s/mig_pinned_proc' = 2,/mig_pinned_proc' = 0,/" \
	  quint/scheduler_publication_contracts.qnt > $(TMPDIR)/mut_mig.qnt
	@if $(QUINT) verify --invariant=inv_all --max-steps=4 $(TMPDIR)/mut_mig.qnt >/dev/null 2>&1; then \
	  rm -f $(TMPDIR)/mut_mig.qnt; echo "FAIL: unpinned migration mutant escaped!"; exit 1; \
	else rm -f $(TMPDIR)/mut_mig.qnt; echo "PASS [NEG-CAUGHT]: unpinned migration peer steal"; fi
	@echo "=== [NEG 8] Quint mutant: unlocked lazy mailbox overwrite ==="
	@sed 's/val winner = if (published_mb == 0) 2 else published_mb/val winner = 2/' \
	  quint/scheduler_publication_contracts.qnt > $(TMPDIR)/mut_mb.qnt
	@if $(QUINT) verify --invariant=inv_all --max-steps=6 $(TMPDIR)/mut_mb.qnt >/dev/null 2>&1; then \
	  rm -f $(TMPDIR)/mut_mb.qnt; echo "FAIL: unlocked mailbox mutant escaped!"; exit 1; \
	else rm -f $(TMPDIR)/mut_mb.qnt; echo "PASS [NEG-CAUGHT]: unlocked lazy mailbox overwrite"; fi
	@echo "=== [NEG 9] Quint mutant: non-atomic promise force overwrite ==="
	@sed 's/val winner = if (promise_cell == 0) 20 else promise_cell/val winner = 20/' \
	  quint/scheduler_publication_contracts.qnt > $(TMPDIR)/mut_prom.qnt
	@if $(QUINT) verify --invariant=inv_all --max-steps=6 $(TMPDIR)/mut_prom.qnt >/dev/null 2>&1; then \
	  rm -f $(TMPDIR)/mut_prom.qnt; echo "FAIL: non-atomic promise mutant escaped!"; exit 1; \
	else rm -f $(TMPDIR)/mut_prom.qnt; echo "PASS [NEG-CAUGHT]: non-atomic promise publication"; fi
