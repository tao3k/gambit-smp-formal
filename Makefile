QUINT ?= quint
CBMC ?= cbmc
LEAN ?= lean
PYTHON ?= python3
TMPDIR ?= /tmp
CBMC_FLAGS := --signed-overflow-check --pointer-check --bounds-check --pointer-overflow-check --unwinding-assertions --unwind 20

.PHONY: verify verify-common verify-official verify-modern-design \
        verify-coverage verify-source-bound \
        verify-lean verify-lean-common verify-lean-official verify-lean-modern-design \
        verify-quint verify-quint-tlc verify-quint-tlc-common verify-quint-tlc-official verify-quint-tlc-modern-design \
        verify-quint-apalache verify-quint-apalache-common verify-quint-apalache-official verify-quint-apalache-modern-design \
        verify-cbmc verify-cbmc-common verify-cbmc-official verify-cbmc-modern-design \
        verify-mutants verify-mutants-common verify-mutants-official verify-mutants-modern-design

verify: verify-official verify-modern-design verify-coverage
	@echo "[ALL-PASS] Unified Gambit SMP formal verification gate succeeded."

verify-common: verify-lean-common verify-quint-tlc-common verify-quint-apalache-common verify-cbmc-common verify-mutants-common
	@echo "[COMMON-PASS] GC-agnostic common SMP formal verification gate succeeded."

verify-official: verify-lean-official verify-quint-tlc-official verify-quint-apalache-official verify-cbmc-official verify-mutants-official
	@echo "[OFFICIAL-PASS] Official Gambit SMP formal verification gate (common + official-gambit: Lean 4 + Quint TLC/Apalache + CBMC + 47 mutants) succeeded."

verify-modern-design: verify-lean-modern-design verify-quint-tlc-modern-design verify-quint-apalache-modern-design verify-cbmc-modern-design verify-mutants-modern-design
	@echo "[MODERN-DESIGN-PASS] Modern Design formal verification gate (common + modern-design: Lean 4 + Quint TLC/Apalache + CBMC + mutants) succeeded."

verify-coverage:
	@echo "=== [GATE] Code-to-Model Entry-Point Completeness & Bypass Self-Test ==="
	$(PYTHON) scripts/audit_entry_points.py --self-test --manifest official-gambit/coverage_manifest.json $(if $(OFFICIAL_GAMBIT_SRC),--gambit-src $(OFFICIAL_GAMBIT_SRC),)
	$(PYTHON) scripts/audit_entry_points.py --manifest modern-design/coverage_manifest.json $(if $(MODERN_GAMBIT_SRC),--gambit-src $(MODERN_GAMBIT_SRC),)

verify-source-bound:
	@if [ -z "$(OFFICIAL_GAMBIT_SRC)" ]; then \
	  echo "Usage: make verify-source-bound OFFICIAL_GAMBIT_SRC=/path/to/gambit"; exit 1; \
	fi
	@echo "=== [GATE] Source-Bound Verbatim C CBMC Verification & Entry-Point Scan ==="
	$(PYTHON) scripts/audit_entry_points.py --manifest official-gambit/coverage_manifest.json --gambit-src $(OFFICIAL_GAMBIT_SRC)
	$(PYTHON) scripts/verify_cbmc_source_bound.py --gambit-src $(OFFICIAL_GAMBIT_SRC) --cbmc $(CBMC)

verify-lean-common:
	@echo "=== [POS] Lean 4 Unbounded Proofs (common) ==="
	@mkdir -p .lean-build
	@for m in SmpFoundation ThreadLockOrderAndScheduler InterruptDelivery; do \
	  echo "--- Lean 4 (common): $$m ---"; \
	  LEAN_PATH=.lean-build $(LEAN) -o .lean-build/$$m.olean common/lean/$$m.lean || exit 1; \
	done
	@echo "--- Lean 4: VerifyCommon (axiom purity gate) ---"
	@OUT=$$(LEAN_PATH=.lean-build $(LEAN) common/lean/VerifyCommon.lean); \
	  echo "$$OUT"; \
	  if echo "$$OUT" | grep -q "sorryAx"; then \
	    echo "FAIL: sorryAx detected in common Lean 4 proofs!"; rm -rf .lean-build; exit 1; \
	  fi
	@rm -rf .lean-build

verify-lean-official:
	@echo "=== [POS] Lean 4 Unbounded Proofs (common + official-gambit) ==="
	@mkdir -p .lean-build
	@for m in SmpFoundation ThreadLockOrderAndScheduler InterruptDelivery; do \
	  echo "--- Lean 4 (common): $$m ---"; \
	  LEAN_PATH=.lean-build $(LEAN) -o .lean-build/$$m.olean common/lean/$$m.lean || exit 1; \
	done
	@for m in SharedStructuresAndLifecycle GlobalPermAndSymkey; do \
	  echo "--- Lean 4 (official-gambit): $$m ---"; \
	  LEAN_PATH=.lean-build $(LEAN) -o .lean-build/$$m.olean official-gambit/lean/$$m.lean || exit 1; \
	done
	@echo "--- Lean 4: VerifyAll (axiom purity gate) ---"
	@OUT=$$(LEAN_PATH=.lean-build $(LEAN) official-gambit/lean/VerifyAll.lean); \
	  echo "$$OUT"; \
	  if echo "$$OUT" | grep -q "sorryAx"; then \
	    echo "FAIL: sorryAx detected in Lean 4 proofs!"; rm -rf .lean-build; exit 1; \
	  fi
	@rm -rf .lean-build

verify-lean-modern-design:
	@echo "=== [POS] Lean 4 Unbounded Proofs (common + modern-design) ==="
	@mkdir -p .lean-build
	@for m in SmpFoundation ThreadLockOrderAndScheduler InterruptDelivery; do \
	  echo "--- Lean 4 (common): $$m ---"; \
	  LEAN_PATH=.lean-build $(LEAN) -o .lean-build/$$m.olean common/lean/$$m.lean || exit 1; \
	done
	@for m in GenerationalNurseryAndBarrier; do \
	  echo "--- Lean 4 (modern-design): $$m ---"; \
	  LEAN_PATH=.lean-build $(LEAN) -o .lean-build/$$m.olean modern-design/lean/$$m.lean || exit 1; \
	done
	@echo "--- Lean 4: VerifyModernDesign (axiom purity gate) ---"
	@OUT=$$(LEAN_PATH=.lean-build $(LEAN) modern-design/lean/VerifyModernDesign.lean); \
	  echo "$$OUT"; \
	  if echo "$$OUT" | grep -q "sorryAx"; then \
	    echo "FAIL: sorryAx detected in modern-design Lean 4 proofs!"; rm -rf .lean-build; exit 1; \
	  fi
	@rm -rf .lean-build

verify-lean: verify-lean-official verify-lean-modern-design

verify-quint: verify-quint-tlc verify-quint-apalache

verify-quint-tlc-common:
	@echo "=== [POS] Quint TLC Exhaustive (common): smp_foundation_contract ==="
	$(QUINT) verify --backend=tlc --invariant=inv_all common/quint/smp_foundation_contract.qnt
	@echo "=== [POS] Quint TLC Exhaustive (common): thread_abandonment_lock_order ==="
	$(QUINT) verify --backend=tlc --invariant=inv_all common/quint/thread_abandonment_lock_order.qnt
	@echo "=== [POS] Quint TLC Exhaustive (common): scheduler_publication_contracts ==="
	$(QUINT) verify --backend=tlc --invariant=inv_all common/quint/scheduler_publication_contracts.qnt
	@echo "=== [POS] Quint TLC Exhaustive (common): interrupt_delivery_contracts ==="
	$(QUINT) verify --backend=tlc --invariant=inv_all common/quint/interrupt_delivery_contracts.qnt

verify-quint-tlc-official: verify-quint-tlc-common
	@echo "=== [POS] Quint TLC Exhaustive (official-gambit): shared_runtime_structures ==="
	$(QUINT) verify --backend=tlc --invariant=inv_all official-gambit/quint/shared_runtime_structures.qnt
	@echo "=== [POS] Quint TLC Exhaustive (official-gambit): lifecycle_memory_io_contracts ==="
	$(QUINT) verify --backend=tlc --invariant=inv_all official-gambit/quint/lifecycle_memory_io_contracts.qnt
	@echo "=== [POS] Quint TLC Exhaustive (official-gambit): global_perm_symkey_contracts ==="
	$(QUINT) verify --backend=tlc --invariant=inv_all official-gambit/quint/global_perm_symkey_contracts.qnt

verify-quint-tlc-modern-design: verify-quint-tlc-common
	@echo "=== [POS] Quint TLC Exhaustive (modern-design): generational_nursery_contracts ==="
	$(QUINT) verify --backend=tlc --invariant=inv_all modern-design/quint/generational_nursery_contracts.qnt

verify-quint-tlc: verify-quint-tlc-official verify-quint-tlc-modern-design

verify-quint-apalache-common:
	@echo "=== [POS] Quint Apalache BMC (common): smp_foundation_contract (max-steps=10) ==="
	$(QUINT) verify --invariant=inv_all --max-steps=10 common/quint/smp_foundation_contract.qnt
	@echo "=== [POS] Quint Apalache BMC (common): thread_abandonment_lock_order (max-steps=10) ==="
	$(QUINT) verify --invariant=inv_all --max-steps=10 common/quint/thread_abandonment_lock_order.qnt
	@echo "=== [POS] Quint Apalache BMC (common): scheduler_publication_contracts (max-steps=12) ==="
	$(QUINT) verify --invariant=inv_all --max-steps=12 common/quint/scheduler_publication_contracts.qnt
	@echo "=== [POS] Quint Apalache BMC (common): interrupt_delivery_contracts (max-steps=12) ==="
	$(QUINT) verify --invariant=inv_all --max-steps=12 common/quint/interrupt_delivery_contracts.qnt

verify-quint-apalache-official: verify-quint-apalache-common
	@echo "=== [POS] Quint Apalache BMC (official-gambit): shared_runtime_structures (max-steps=12) ==="
	$(QUINT) verify --invariant=inv_all --max-steps=12 official-gambit/quint/shared_runtime_structures.qnt
	@echo "=== [POS] Quint Apalache BMC (official-gambit): lifecycle_memory_io_contracts (max-steps=10) ==="
	$(QUINT) verify --invariant=inv_all --max-steps=10 official-gambit/quint/lifecycle_memory_io_contracts.qnt
	@echo "=== [POS] Quint Apalache BMC (official-gambit): global_perm_symkey_contracts (max-steps=10) ==="
	$(QUINT) verify --invariant=inv_all --max-steps=10 official-gambit/quint/global_perm_symkey_contracts.qnt

verify-quint-apalache-modern-design: verify-quint-apalache-common
	@echo "=== [POS] Quint Apalache BMC (modern-design): generational_nursery_contracts (max-steps=10) ==="
	$(QUINT) verify --invariant=inv_all --max-steps=10 modern-design/quint/generational_nursery_contracts.qnt

verify-quint-apalache: verify-quint-apalache-official verify-quint-apalache-modern-design

verify-cbmc-common:
	@echo "=== [POS] CBMC Symbolic (common): smp_foundation_cbmc ==="
	$(CBMC) $(CBMC_FLAGS) common/cbmc/smp_foundation_cbmc.c
	@echo "=== [POS] CBMC Symbolic (common): smp_interrupt_cbmc ==="
	$(CBMC) $(CBMC_FLAGS) common/cbmc/smp_interrupt_cbmc.c

verify-cbmc-official: verify-cbmc-common
	@echo "=== [POS] CBMC Symbolic (official-gambit): smp_lifecycle_cbmc ==="
	$(CBMC) $(CBMC_FLAGS) official-gambit/cbmc/smp_lifecycle_cbmc.c
	@echo "=== [POS] CBMC Symbolic (official-gambit): smp_global_mem_cbmc ==="
	$(CBMC) $(CBMC_FLAGS) official-gambit/cbmc/smp_global_mem_cbmc.c

verify-cbmc-modern-design: verify-cbmc-common
	@echo "=== [POS] CBMC Symbolic (modern-design): generational_nursery_cbmc ==="
	$(CBMC) $(CBMC_FLAGS) modern-design/cbmc/generational_nursery_cbmc.c

verify-cbmc: verify-cbmc-official verify-cbmc-modern-design

verify-mutants-common:
	@echo "=== [NEG 1] CBMC mutant: signed FAA overflow UB ==="
	@if $(CBMC) -DMUTANT_SIGNED_FAA --signed-overflow-check --unwind 20 common/cbmc/smp_foundation_cbmc.c >/dev/null 2>&1; then \
	  echo "FAIL: MUTANT_SIGNED_FAA escaped!"; exit 1; \
	else echo "PASS [NEG-CAUGHT]: MUTANT_SIGNED_FAA"; fi
	@echo "=== [NEG 2] CBMC mutant: unguarded NULL pstate detach ==="
	@if $(CBMC) -DMUTANT_NULL_PSTATE --pointer-check --unwind 20 common/cbmc/smp_foundation_cbmc.c >/dev/null 2>&1; then \
	  echo "FAIL: MUTANT_NULL_PSTATE escaped!"; exit 1; \
	else echo "PASS [NEG-CAUGHT]: MUTANT_NULL_PSTATE"; fi
	@echo "=== [NEG 3] Quint mutant: uncoupled --enable-smp configuration ==="
	@sed 's/val tv = (m == "enable") or (s == "enable" and m == "default")/val tv = (m == "enable")/' \
	  common/quint/smp_foundation_contract.qnt > $(TMPDIR)/mut_smp_cfg.qnt
	@if $(QUINT) verify --backend=tlc --invariant=inv_all $(TMPDIR)/mut_smp_cfg.qnt >/dev/null 2>&1; then \
	  rm -f $(TMPDIR)/mut_smp_cfg.qnt; echo "FAIL: uncoupled configure mutant escaped!"; exit 1; \
	else rm -f $(TMPDIR)/mut_smp_cfg.qnt; echo "PASS [NEG-CAUGHT]: uncoupled --enable-smp"; fi
	@echo "=== [NEG 4] Quint mutant: non-atomic debug_settings lost update ==="
	@sed 's/val ok = (dbg_settings == t1_read)/val ok = true/' \
	  common/quint/smp_foundation_contract.qnt > $(TMPDIR)/mut_smp_dbg.qnt
	@if $(QUINT) verify --backend=tlc --invariant=inv_all $(TMPDIR)/mut_smp_dbg.qnt >/dev/null 2>&1; then \
	  rm -f $(TMPDIR)/mut_smp_dbg.qnt; echo "FAIL: lost-update mutant escaped!"; exit 1; \
	else rm -f $(TMPDIR)/mut_smp_dbg.qnt; echo "PASS [NEG-CAUGHT]: non-atomic debug_settings"; fi
	@echo "=== [NEG 5] Quint mutant: thread-end holds thread lock into btq-abandon ==="
	@sed "s/t_holder' = t_holder,/t_holder' = t_holder.set(2, \"ender\"),/" \
	  common/quint/thread_abandonment_lock_order.qnt > $(TMPDIR)/mut_abandon_lock.qnt
	@if $(QUINT) verify --backend=tlc --invariant=inv_all $(TMPDIR)/mut_abandon_lock.qnt >/dev/null 2>&1; then \
	  rm -f $(TMPDIR)/mut_abandon_lock.qnt; echo "FAIL: lock-order mutant escaped!"; exit 1; \
	else rm -f $(TMPDIR)/mut_abandon_lock.qnt; echo "PASS [NEG-CAUGHT]: thread->btq lock-order inversion"; fi
	@echo "=== [NEG 6] Quint mutant: unlocked tgroup enumeration self-loop ==="
	@sed 's/tgroup_lock'\'' = "enum",/tgroup_lock'\'' = "none",/' \
	  common/quint/scheduler_publication_contracts.qnt > $(TMPDIR)/mut_tgroup.qnt
	@if $(QUINT) verify --backend=tlc --invariant=inv_all $(TMPDIR)/mut_tgroup.qnt >/dev/null 2>&1; then \
	  rm -f $(TMPDIR)/mut_tgroup.qnt; echo "FAIL: unlocked tgroup mutant escaped!"; exit 1; \
	else rm -f $(TMPDIR)/mut_tgroup.qnt; echo "PASS [NEG-CAUGHT]: unlocked tgroup self-loop"; fi
	@echo "=== [NEG 7] Quint mutant: unpinned cross-core C-return migration ==="
	@sed "s/mig_pinned_proc' = 2,/mig_pinned_proc' = 0,/" \
	  common/quint/scheduler_publication_contracts.qnt > $(TMPDIR)/mut_mig.qnt
	@if $(QUINT) verify --backend=tlc --invariant=inv_all $(TMPDIR)/mut_mig.qnt >/dev/null 2>&1; then \
	  rm -f $(TMPDIR)/mut_mig.qnt; echo "FAIL: unpinned migration mutant escaped!"; exit 1; \
	else rm -f $(TMPDIR)/mut_mig.qnt; echo "PASS [NEG-CAUGHT]: unpinned migration peer steal"; fi
	@echo "=== [NEG 8] Quint mutant: unlocked lazy mailbox overwrite ==="
	@sed 's/val winner = if (published_mb == 0) 2 else published_mb/val winner = 2/' \
	  common/quint/scheduler_publication_contracts.qnt > $(TMPDIR)/mut_mb.qnt
	@if $(QUINT) verify --backend=tlc --invariant=inv_all $(TMPDIR)/mut_mb.qnt >/dev/null 2>&1; then \
	  rm -f $(TMPDIR)/mut_mb.qnt; echo "FAIL: unlocked mailbox mutant escaped!"; exit 1; \
	else rm -f $(TMPDIR)/mut_mb.qnt; echo "PASS [NEG-CAUGHT]: unlocked lazy mailbox overwrite"; fi
	@echo "=== [NEG 9] Quint mutant: non-atomic promise force overwrite ==="
	@sed 's/val winner = if (promise_cell == 0) 20 else promise_cell/val winner = 20/' \
	  common/quint/scheduler_publication_contracts.qnt > $(TMPDIR)/mut_prom.qnt
	@if $(QUINT) verify --backend=tlc --invariant=inv_all $(TMPDIR)/mut_prom.qnt >/dev/null 2>&1; then \
	  rm -f $(TMPDIR)/mut_prom.qnt; echo "FAIL: non-atomic promise mutant escaped!"; exit 1; \
	else rm -f $(TMPDIR)/mut_prom.qnt; echo "PASS [NEG-CAUGHT]: non-atomic promise publication"; fi
	@echo "=== [NEG 20] Quint mutant: get_next_high_level_interrupt leaves stale next link ==="
	@sed 's/val detach_on_pop = true/val detach_on_pop = false/' \
	  common/quint/interrupt_delivery_contracts.qnt > $(TMPDIR)/mut_intr_detach.qnt
	@if $(QUINT) verify --backend=tlc --invariant=inv_all $(TMPDIR)/mut_intr_detach.qnt >/dev/null 2>&1; then \
	  rm -f $(TMPDIR)/mut_intr_detach.qnt; echo "FAIL: stale interrupt next-link mutant escaped!"; exit 1; \
	else rm -f $(TMPDIR)/mut_intr_detach.qnt; echo "PASS [NEG-CAUGHT]: stale interrupt next-link aliasing"; fi
	@echo "=== [NEG 21] Quint mutant: get_next_high_level_interrupt omits INTR_OTHER re-arm ==="
	@sed 's/val rearm_when_more = true/val rearm_when_more = false/' \
	  common/quint/interrupt_delivery_contracts.qnt > $(TMPDIR)/mut_intr_rearm.qnt
	@if $(QUINT) verify --backend=tlc --invariant=inv_all $(TMPDIR)/mut_intr_rearm.qnt >/dev/null 2>&1; then \
	  rm -f $(TMPDIR)/mut_intr_rearm.qnt; echo "FAIL: missing INTR_OTHER re-arm mutant escaped!"; exit 1; \
	else rm -f $(TMPDIR)/mut_intr_rearm.qnt; echo "PASS [NEG-CAUGHT]: stranded INTR_OTHER queue on non-local exit"; fi
	@echo "=== [NEG 22] Quint mutant: service_interrupts omits Dekker barrier after STACK_TRIP_OFF ==="
	@sed 's/val dekker_fence = true/val dekker_fence = false/' \
	  common/quint/interrupt_delivery_contracts.qnt > $(TMPDIR)/mut_intr_dekker.qnt
	@if $(QUINT) verify --backend=tlc --invariant=inv_all $(TMPDIR)/mut_intr_dekker.qnt >/dev/null 2>&1; then \
	  rm -f $(TMPDIR)/mut_intr_dekker.qnt; echo "FAIL: Dekker barrier mutant escaped!"; exit 1; \
	else rm -f $(TMPDIR)/mut_intr_dekker.qnt; echo "PASS [NEG-CAUGHT]: lost stack_trip without Dekker barrier"; fi
	@echo "=== [NEG 23] Quint mutant: async ##thread-intr! raises on idle processor for terminated target ==="
	@sed 's/val async_safe_on_terminated = true/val async_safe_on_terminated = false/' \
	  common/quint/interrupt_delivery_contracts.qnt > $(TMPDIR)/mut_intr_async_idle.qnt
	@if $(QUINT) verify --backend=tlc --invariant=inv_all $(TMPDIR)/mut_intr_async_idle.qnt >/dev/null 2>&1; then \
	  rm -f $(TMPDIR)/mut_intr_async_idle.qnt; echo "FAIL: async idle-processor raise mutant escaped!"; exit 1; \
	else rm -f $(TMPDIR)/mut_intr_async_idle.qnt; echo "PASS [NEG-CAUGHT]: idle-processor async raise on terminated target"; fi
	@echo "=== [NEG 24] Quint mutant: sync ##thread-intr! leaks owned result-mutex on target termination ==="
	@sed 's/val sync_uses_anonymous_lock = true/val sync_uses_anonymous_lock = false/' \
	  common/quint/interrupt_delivery_contracts.qnt > $(TMPDIR)/mut_intr_sync_leak.qnt
	@if $(QUINT) verify --backend=tlc --invariant=inv_all $(TMPDIR)/mut_intr_sync_leak.qnt >/dev/null 2>&1; then \
	  rm -f $(TMPDIR)/mut_intr_sync_leak.qnt; echo "FAIL: sync result-mutex leak mutant escaped!"; exit 1; \
	else rm -f $(TMPDIR)/mut_intr_sync_leak.qnt; echo "PASS [NEG-CAUGHT]: sync result-mutex owner leak on abandon"; fi
	@echo "=== [NEG 25] CBMC mutant: unsigned stack offset negation OOB ==="
	@if $(CBMC) -DMUTANT_UNSIGNED_STK --pointer-check --bounds-check --pointer-overflow-check --unwind 20 common/cbmc/smp_foundation_cbmc.c >/dev/null 2>&1; then \
	  echo "FAIL: MUTANT_UNSIGNED_STK escaped!"; exit 1; \
	else echo "PASS [NEG-CAUGHT]: MUTANT_UNSIGNED_STK"; fi
	@echo "=== [NEG 27] CBMC mutant: interrupt pop leaves stale next link ==="
	@if $(CBMC) -DMUTANT_INTR_NO_DETACH --unwind 20 common/cbmc/smp_interrupt_cbmc.c >/dev/null 2>&1; then \
	  echo "FAIL: MUTANT_INTR_NO_DETACH escaped!"; exit 1; \
	else echo "PASS [NEG-CAUGHT]: MUTANT_INTR_NO_DETACH"; fi
	@echo "=== [NEG 28] CBMC mutant: interrupt pop omits INTR_OTHER re-arm ==="
	@if $(CBMC) -DMUTANT_INTR_NO_REARM --unwind 20 common/cbmc/smp_interrupt_cbmc.c >/dev/null 2>&1; then \
	  echo "FAIL: MUTANT_INTR_NO_REARM escaped!"; exit 1; \
	else echo "PASS [NEG-CAUGHT]: MUTANT_INTR_NO_REARM"; fi
	@echo "=== [NEG 29] CBMC mutant: signed ticket counter overflow UB ==="
	@if $(CBMC) -DMUTANT_SIGNED_TICKET --signed-overflow-check --unwind 20 common/cbmc/smp_interrupt_cbmc.c >/dev/null 2>&1; then \
	  echo "FAIL: MUTANT_SIGNED_TICKET escaped!"; exit 1; \
	else echo "PASS [NEG-CAUGHT]: MUTANT_SIGNED_TICKET"; fi
	@echo "=== [NEG 37] Quint mutant: promise chain skips intermediate memoization ==="
	@sed 's/val merge_middle = true/val merge_middle = false/' \
	  common/quint/scheduler_publication_contracts.qnt > $(TMPDIR)/mut_prom_chain.qnt
	@if $(QUINT) verify --backend=tlc --invariant=inv_all $(TMPDIR)/mut_prom_chain.qnt >/dev/null 2>&1; then \
	  rm -f $(TMPDIR)/mut_prom_chain.qnt; echo "FAIL: promise chain mutant escaped!"; exit 1; \
	else rm -f $(TMPDIR)/mut_prom_chain.qnt; echo "PASS [NEG-CAUGHT]: promise chain skipped intermediate"; fi
	@echo "=== [NEG 39] CBMC mutant: checked vector-inc! non-atomic check then fetch-add ==="
	@if $(CBMC) -DMUTANT_UNCHECKED_REF_THEN_FAA --unwind 20 common/cbmc/smp_foundation_cbmc.c >/dev/null 2>&1; then \
	  echo "FAIL: MUTANT_UNCHECKED_REF_THEN_FAA escaped!"; exit 1; \
	else echo "PASS [NEG-CAUGHT]: MUTANT_UNCHECKED_REF_THEN_FAA"; fi
	@echo "=== [NEG 40] Quint mutant: procedural interrupt clears INTR_OTHER after empty unlock ==="
	@sed 's/val ack_before_drain = true/val ack_before_drain = false/' \
	  common/quint/interrupt_delivery_contracts.qnt > $(TMPDIR)/mut_proc_ack.qnt
	@if $(QUINT) verify --backend=tlc --invariant=inv_all $(TMPDIR)/mut_proc_ack.qnt >/dev/null 2>&1; then \
	  rm -f $(TMPDIR)/mut_proc_ack.qnt; echo "FAIL: proc-intr lost-wakeup mutant escaped!"; exit 1; \
	else rm -f $(TMPDIR)/mut_proc_ack.qnt; echo "PASS [NEG-CAUGHT]: procedural interrupt lost wakeup"; fi
	@echo "=== [NEG 41] CBMC mutant: procedural interrupt double-unlock on callback error ==="
	@if $(CBMC) -DMUTANT_PROC_DOUBLE_UNLOCK --unwind 20 common/cbmc/smp_interrupt_cbmc.c >/dev/null 2>&1; then \
	  echo "FAIL: MUTANT_PROC_DOUBLE_UNLOCK escaped!"; exit 1; \
	else echo "PASS [NEG-CAUGHT]: MUTANT_PROC_DOUBLE_UNLOCK"; fi
	@echo "=== [NEG 42] Quint mutant: thread exit clears end-condvar before abandoning mutexes ==="
	@sed 's/val defer_end_cv_clear = true/val defer_end_cv_clear = false/' \
	  common/quint/thread_abandonment_lock_order.qnt > $(TMPDIR)/mut_end_cv.qnt
	@if $(QUINT) verify --backend=tlc --invariant=inv_all $(TMPDIR)/mut_end_cv.qnt >/dev/null 2>&1; then \
	  rm -f $(TMPDIR)/mut_end_cv.qnt; echo "FAIL: early end-condvar mutant escaped!"; exit 1; \
	else rm -f $(TMPDIR)/mut_end_cv.qnt; echo "PASS [NEG-CAUGHT]: late joiner observed unabandoned mutex"; fi
	@echo "=== [NEG 45] Quint mutant: thread exit omits cont=#t barrier during abandonment ==="
	@sed 's/val set_cont_barrier = true/val set_cont_barrier = false/' \
	  common/quint/thread_abandonment_lock_order.qnt > $(TMPDIR)/mut_cont_bar.qnt
	@if $(QUINT) verify --backend=tlc --invariant=inv_all $(TMPDIR)/mut_cont_bar.qnt >/dev/null 2>&1; then \
	  rm -f $(TMPDIR)/mut_cont_bar.qnt; echo "FAIL: missing cont barrier mutant escaped!"; exit 1; \
	else rm -f $(TMPDIR)/mut_cont_bar.qnt; echo "PASS [NEG-CAUGHT]: exiting thread linked new mutex during abandon"; fi

verify-mutants-official: verify-mutants-common
	@echo "=== [NEG 10] Quint mutant: gcht rehash ignores live cursor pin ==="
	@sed 's/and (gcht_cursors == 0)/and true/' \
	  official-gambit/quint/shared_runtime_structures.qnt > $(TMPDIR)/mut_gcht.qnt
	@if $(QUINT) verify --backend=tlc --invariant=inv_all $(TMPDIR)/mut_gcht.qnt >/dev/null 2>&1; then \
	  rm -f $(TMPDIR)/mut_gcht.qnt; echo "FAIL: gcht RW-lock mutant escaped!"; exit 1; \
	else rm -f $(TMPDIR)/mut_gcht.qnt; echo "PASS [NEG-CAUGHT]: gcht rehash vs live cursor"; fi
	@echo "=== [NEG 11] Quint mutant: will drain only pops local processor (strands P1) ==="
	@sed "s/p1_wills' = 0,/p1_wills' = p1_wills,/" \
	  official-gambit/quint/shared_runtime_structures.qnt > $(TMPDIR)/mut_will_strand.qnt
	@if $(QUINT) verify --backend=tlc --invariant=inv_all $(TMPDIR)/mut_will_strand.qnt >/dev/null 2>&1; then \
	  rm -f $(TMPDIR)/mut_will_strand.qnt; echo "FAIL: stranded-will mutant escaped!"; exit 1; \
	else rm -f $(TMPDIR)/mut_will_strand.qnt; echo "PASS [NEG-CAUGHT]: stranded idle-processor will"; fi
	@echo "=== [NEG 12] Quint mutant: will finalization re-enters on nested INTR_GC ==="
	@sed 's/val skip_nested = true/val skip_nested = false/' \
	  official-gambit/quint/shared_runtime_structures.qnt > $(TMPDIR)/mut_will_reent.qnt
	@if $(QUINT) verify --backend=tlc --invariant=inv_all $(TMPDIR)/mut_will_reent.qnt >/dev/null 2>&1; then \
	  rm -f $(TMPDIR)/mut_will_reent.qnt; echo "FAIL: will reentrancy mutant escaped!"; exit 1; \
	else rm -f $(TMPDIR)/mut_will_reent.qnt; echo "PASS [NEG-CAUGHT]: nested will finalization self-deadlock"; fi
	@echo "=== [NEG 13] Quint mutant: non-CAS registered-modules drops concurrent entry ==="
	@sed 's/val cas_ok = (mods_m1 == reg2_snap_m1)/val cas_ok = true/' \
	  official-gambit/quint/shared_runtime_structures.qnt > $(TMPDIR)/mut_mods.qnt
	@if $(QUINT) verify --backend=tlc --invariant=inv_all $(TMPDIR)/mut_mods.qnt >/dev/null 2>&1; then \
	  rm -f $(TMPDIR)/mut_mods.qnt; echo "FAIL: registered-modules mutant escaped!"; exit 1; \
	else rm -f $(TMPDIR)/mut_mods.qnt; echo "PASS [NEG-CAUGHT]: unlocked registered-modules lost entry"; fi
	@echo "=== [NEG 14] Quint mutant: separate per-endpoint pipe mutexes ==="
	@sed 's/pipe_mutex == "none", \/\/ fixed: shares the SAME mutex as reader/true,/' \
	  official-gambit/quint/shared_runtime_structures.qnt > $(TMPDIR)/mut_pipe.qnt
	@if $(QUINT) verify --backend=tlc --invariant=inv_all $(TMPDIR)/mut_pipe.qnt >/dev/null 2>&1; then \
	  rm -f $(TMPDIR)/mut_pipe.qnt; echo "FAIL: split-mutex pipe mutant escaped!"; exit 1; \
	else rm -f $(TMPDIR)/mut_pipe.qnt; echo "PASS [NEG-CAUGHT]: split-mutex pipe concurrent FIFO corruption"; fi
	@echo "=== [NEG 15] Quint mutant: priority-set leaks thread spinlock ==="
	@sed "s/prio_lock_held' = false,/prio_lock_held' = true,/" \
	  official-gambit/quint/lifecycle_memory_io_contracts.qnt > $(TMPDIR)/mut_prio.qnt
	@if $(QUINT) verify --backend=tlc --invariant=inv_all $(TMPDIR)/mut_prio.qnt >/dev/null 2>&1; then \
	  rm -f $(TMPDIR)/mut_prio.qnt; echo "FAIL: priority lock-leak mutant escaped!"; exit 1; \
	else rm -f $(TMPDIR)/mut_prio.qnt; echo "PASS [NEG-CAUGHT]: priority-set leaked thread lock"; fi
	@echo "=== [NEG 16] Quint mutant: unbounded heap resize skips lower_bound_nb_sections ==="
	@sed 's/val clamped = if (base_calc < lower_bound) lower_bound else base_calc/val clamped = base_calc/' \
	  official-gambit/quint/lifecycle_memory_io_contracts.qnt > $(TMPDIR)/mut_resize.qnt
	@if $(QUINT) verify --backend=tlc --invariant=inv_all $(TMPDIR)/mut_resize.qnt >/dev/null 2>&1; then \
	  rm -f $(TMPDIR)/mut_resize.qnt; echo "FAIL: resize floor mutant escaped!"; exit 1; \
	else rm -f $(TMPDIR)/mut_resize.qnt; echo "PASS [NEG-CAUGHT]: unbounded heap resize underflow"; fi
	@echo "=== [NEG 17] Quint mutant: os_condvar_select omits device_add_ref borrow ==="
	@sed "s/dev_refcount' = dev_refcount + 1,/dev_refcount' = dev_refcount,/" \
	  official-gambit/quint/lifecycle_memory_io_contracts.qnt > $(TMPDIR)/mut_select_uaf.qnt
	@if $(QUINT) verify --backend=tlc --invariant=inv_all $(TMPDIR)/mut_select_uaf.qnt >/dev/null 2>&1; then \
	  rm -f $(TMPDIR)/mut_select_uaf.qnt; echo "FAIL: select UAF mutant escaped!"; exit 1; \
	else rm -f $(TMPDIR)/mut_select_uaf.qnt; echo "PASS [NEG-CAUGHT]: os_condvar_select concurrent close UAF"; fi
	@echo "=== [NEG 18] CBMC mutant: unguarded fdset write out-of-bounds ==="
	@if $(CBMC) -DMUTANT_FD_OOB --bounds-check --unwind 20 official-gambit/cbmc/smp_lifecycle_cbmc.c >/dev/null 2>&1; then \
	  echo "FAIL: MUTANT_FD_OOB escaped!"; exit 1; \
	else echo "PASS [NEG-CAUGHT]: MUTANT_FD_OOB"; fi
	@echo "=== [NEG 19] Quint mutant: ticketlock without load-acquire allows stale queue read ==="
	@sed 's/val acquire_fence = true/val acquire_fence = false/' \
	  official-gambit/quint/lifecycle_memory_io_contracts.qnt > $(TMPDIR)/mut_ticketlock_acq.qnt
	@if $(QUINT) verify --backend=tlc --invariant=inv_all $(TMPDIR)/mut_ticketlock_acq.qnt >/dev/null 2>&1; then \
	  rm -f $(TMPDIR)/mut_ticketlock_acq.qnt; echo "FAIL: ticketlock acquire mutant escaped!"; exit 1; \
	else rm -f $(TMPDIR)/mut_ticketlock_acq.qnt; echo "PASS [NEG-CAUGHT]: ticketlock missing load-acquire"; fi
	@echo "=== [NEG 26] CBMC mutant: unbounded heap resize skips lower bound ==="
	@if $(CBMC) -DMUTANT_NO_HEAP_FLOOR --bounds-check --unwind 20 official-gambit/cbmc/smp_lifecycle_cbmc.c >/dev/null 2>&1; then \
	  echo "FAIL: MUTANT_NO_HEAP_FLOOR escaped!"; exit 1; \
	else echo "PASS [NEG-CAUGHT]: MUTANT_NO_HEAP_FLOOR"; fi
	@echo "=== [NEG 30] Quint mutant: unlocked permanent bump allocator ==="
	@sed 's/val use_perm_lock = true/val use_perm_lock = false/' \
	  official-gambit/quint/global_perm_symkey_contracts.qnt > $(TMPDIR)/mut_perm_lock.qnt
	@if $(QUINT) verify --backend=tlc --invariant=inv_all $(TMPDIR)/mut_perm_lock.qnt >/dev/null 2>&1; then \
	  rm -f $(TMPDIR)/mut_perm_lock.qnt; echo "FAIL: unlocked perm allocator mutant escaped!"; exit 1; \
	else rm -f $(TMPDIR)/mut_perm_lock.qnt; echo "PASS [NEG-CAUGHT]: unlocked permanent allocator overlap"; fi
	@echo "=== [NEG 31] Quint mutant: unlocked symbol/keyword interning ==="
	@sed 's/val use_sym_lock = true/val use_sym_lock = false/' \
	  official-gambit/quint/global_perm_symkey_contracts.qnt > $(TMPDIR)/mut_sym_lock.qnt
	@if $(QUINT) verify --backend=tlc --invariant=inv_all $(TMPDIR)/mut_sym_lock.qnt >/dev/null 2>&1; then \
	  rm -f $(TMPDIR)/mut_sym_lock.qnt; echo "FAIL: unlocked symkey interning mutant escaped!"; exit 1; \
	else rm -f $(TMPDIR)/mut_sym_lock.qnt; echo "PASS [NEG-CAUGHT]: unlocked symkey duplicate intern"; fi
	@echo "=== [NEG 32] Quint mutant: unlocked global-variable slot creation ==="
	@sed 's/val use_glo_lock = true/val use_glo_lock = false/' \
	  official-gambit/quint/global_perm_symkey_contracts.qnt > $(TMPDIR)/mut_glo_lock.qnt
	@if $(QUINT) verify --backend=tlc --invariant=inv_all $(TMPDIR)/mut_glo_lock.qnt >/dev/null 2>&1; then \
	  rm -f $(TMPDIR)/mut_glo_lock.qnt; echo "FAIL: unlocked global-var creation mutant escaped!"; exit 1; \
	else rm -f $(TMPDIR)/mut_glo_lock.qnt; echo "PASS [NEG-CAUGHT]: unlocked global-var duplicate slot"; fi
	@echo "=== [NEG 33] Quint mutant: non-atomic still-object refcount inc/dec ==="
	@sed 's/val atomic_still_rc = true/val atomic_still_rc = false/' \
	  official-gambit/quint/global_perm_symkey_contracts.qnt > $(TMPDIR)/mut_still_rc.qnt
	@if $(QUINT) verify --backend=tlc --invariant=inv_all $(TMPDIR)/mut_still_rc.qnt >/dev/null 2>&1; then \
	  rm -f $(TMPDIR)/mut_still_rc.qnt; echo "FAIL: non-atomic still refcount mutant escaped!"; exit 1; \
	else rm -f $(TMPDIR)/mut_still_rc.qnt; echo "PASS [NEG-CAUGHT]: non-atomic still-object refcount lost update"; fi
	@echo "=== [NEG 34] Quint mutant: non-CAS GCHT rehash-clear overwrites cursor unpin ==="
	@sed 's/val cas_clear_rehash = true/val cas_clear_rehash = false/' \
	  official-gambit/quint/global_perm_symkey_contracts.qnt > $(TMPDIR)/mut_gcht_clear.qnt
	@if $(QUINT) verify --backend=tlc --invariant=inv_all $(TMPDIR)/mut_gcht_clear.qnt >/dev/null 2>&1; then \
	  rm -f $(TMPDIR)/mut_gcht_clear.qnt; echo "FAIL: non-CAS GCHT rehash-clear mutant escaped!"; exit 1; \
	else rm -f $(TMPDIR)/mut_gcht_clear.qnt; echo "PASS [NEG-CAUGHT]: non-CAS GCHT rehash-clear cursor leak"; fi
	@echo "=== [NEG 35] CBMC mutant: GCHT cursor-pin allows pinning while REHASHING bit set ==="
	@if $(CBMC) -DMUTANT_GCHT_ALLOW_REHASH_PIN --unwind 20 official-gambit/cbmc/smp_global_mem_cbmc.c >/dev/null 2>&1; then \
	  echo "FAIL: MUTANT_GCHT_ALLOW_REHASH_PIN escaped!"; exit 1; \
	else echo "PASS [NEG-CAUGHT]: MUTANT_GCHT_ALLOW_REHASH_PIN"; fi
	@echo "=== [NEG 36] CBMC mutant: Win32 device_process PASS_CHECK omits wakeup without SIGCHLD ==="
	@if $(CBMC) -DMUTANT_WIN32_PROC_NO_WAKEUP --unwind 20 official-gambit/cbmc/smp_lifecycle_cbmc.c >/dev/null 2>&1; then \
	  echo "FAIL: MUTANT_WIN32_PROC_NO_WAKEUP escaped!"; exit 1; \
	else echo "PASS [NEG-CAUGHT]: MUTANT_WIN32_PROC_NO_WAKEUP"; fi
	@echo "=== [NEG 38] Quint mutant: will finalization guard leaks on call/cc escape ==="
	@sed 's/val use_dynamic_wind = true/val use_dynamic_wind = false/' \
	  official-gambit/quint/shared_runtime_structures.qnt > $(TMPDIR)/mut_will_cc.qnt
	@if $(QUINT) verify --backend=tlc --invariant=inv_all $(TMPDIR)/mut_will_cc.qnt >/dev/null 2>&1; then \
	  rm -f $(TMPDIR)/mut_will_cc.qnt; echo "FAIL: will call/cc escape mutant escaped!"; exit 1; \
	else rm -f $(TMPDIR)/mut_will_cc.qnt; echo "PASS [NEG-CAUGHT]: will guard leaked on call/cc escape"; fi
	@echo "=== [NEG 43] Quint mutant: symkey foldl traverses NEXT links unlocked during rehash ==="
	@sed 's/val use_snapshot = true/val use_snapshot = false/' \
	  official-gambit/quint/global_perm_symkey_contracts.qnt > $(TMPDIR)/mut_sym_fold.qnt
	@if $(QUINT) verify --backend=tlc --invariant=inv_all $(TMPDIR)/mut_sym_fold.qnt >/dev/null 2>&1; then \
	  rm -f $(TMPDIR)/mut_sym_fold.qnt; echo "FAIL: symkey foldl mutant escaped!"; exit 1; \
	else rm -f $(TMPDIR)/mut_sym_fold.qnt; echo "PASS [NEG-CAUGHT]: unlocked symkey foldl missed symbol"; fi
	@echo "=== [NEG 44] CBMC mutant: select_abort omits fdset resize for high inherited fd ==="
	@if $(CBMC) -DMUTANT_NO_ABORT_FD_RESIZE --unwind 20 official-gambit/cbmc/smp_lifecycle_cbmc.c >/dev/null 2>&1; then \
	  echo "FAIL: MUTANT_NO_ABORT_FD_RESIZE escaped!"; exit 1; \
	else echo "PASS [NEG-CAUGHT]: MUTANT_NO_ABORT_FD_RESIZE"; fi
	@echo "=== [NEG 46] Quint mutant: exact-fit symkey snapshot livelocks under continuous growth ==="
	@sed 's/val use_geometric_headroom = true/val use_geometric_headroom = false/' \
	  official-gambit/quint/global_perm_symkey_contracts.qnt > $(TMPDIR)/mut_snap_livelock.qnt
	@if $(QUINT) verify --backend=tlc --invariant=inv_all $(TMPDIR)/mut_snap_livelock.qnt >/dev/null 2>&1; then \
	  rm -f $(TMPDIR)/mut_snap_livelock.qnt; echo "FAIL: exact-fit symkey snapshot livelock mutant escaped!"; exit 1; \
	else rm -f $(TMPDIR)/mut_snap_livelock.qnt; echo "PASS [NEG-CAUGHT]: exact-fit symkey snapshot livelock"; fi
	@echo "=== [NEG 47] CBMC mutant: Win32 socket close calls CloseHandle(io_event) while select holds ref ==="
	@if $(CBMC) -DMUTANT_WIN32_CLOSE_IO_EVENT_EARLY --unwind 20 official-gambit/cbmc/smp_lifecycle_cbmc.c >/dev/null 2>&1; then \
	  echo "FAIL: MUTANT_WIN32_CLOSE_IO_EVENT_EARLY escaped!"; exit 1; \
	else echo "PASS [NEG-CAUGHT]: MUTANT_WIN32_CLOSE_IO_EVENT_EARLY"; fi

verify-mutants-modern-design: verify-mutants-common
	@echo "=== [NEG M1] Quint mutant: mature->young store omits write barrier ==="
	@sed 's/val run_write_barrier = true/val run_write_barrier = false/' \
	  modern-design/quint/generational_nursery_contracts.qnt > $(TMPDIR)/mut_md_wb.qnt
	@if $(QUINT) verify --backend=tlc --invariant=inv_all $(TMPDIR)/mut_md_wb.qnt >/dev/null 2>&1; then \
	  rm -f $(TMPDIR)/mut_md_wb.qnt; echo "FAIL: missing write-barrier mutant escaped!"; exit 1; \
	else rm -f $(TMPDIR)/mut_md_wb.qnt; echo "PASS [NEG-CAUGHT]: missing generational write barrier"; fi
	@echo "=== [NEG M2] Quint mutant: cross-core escape omits local_young_escaped_ flag ==="
	@sed 's/val set_escape_flag = true/val set_escape_flag = false/' \
	  modern-design/quint/generational_nursery_contracts.qnt > $(TMPDIR)/mut_md_esc.qnt
	@if $(QUINT) verify --backend=tlc --invariant=inv_all $(TMPDIR)/mut_md_esc.qnt >/dev/null 2>&1; then \
	  rm -f $(TMPDIR)/mut_md_esc.qnt; echo "FAIL: missing escape-flag mutant escaped!"; exit 1; \
	else rm -f $(TMPDIR)/mut_md_esc.qnt; echo "PASS [NEG-CAUGHT]: missing local_young_escaped_ cross-core UAF"; fi
	@echo "=== [NEG M3] Quint mutant: local nursery sweeps unmarked children after tracer abort ==="
	@sed 's/val skip_sweep_on_abort = true/val skip_sweep_on_abort = false/' \
	  modern-design/quint/generational_nursery_contracts.qnt > $(TMPDIR)/mut_md_abort.qnt
	@if $(QUINT) verify --backend=tlc --invariant=inv_all $(TMPDIR)/mut_md_abort.qnt >/dev/null 2>&1; then \
	  rm -f $(TMPDIR)/mut_md_abort.qnt; echo "FAIL: sweep-on-abort mutant escaped!"; exit 1; \
	else rm -f $(TMPDIR)/mut_md_abort.qnt; echo "PASS [NEG-CAUGHT]: local nursery sweep after conservative abort"; fi
	@echo "=== [NEG M4] Quint mutant: local nursery runs during active concurrent major GC ==="
	@sed 's/val check_major_guard = true/val check_major_guard = false/' \
	  modern-design/quint/generational_nursery_contracts.qnt > $(TMPDIR)/mut_md_major.qnt
	@if $(QUINT) verify --backend=tlc --invariant=inv_all $(TMPDIR)/mut_md_major.qnt >/dev/null 2>&1; then \
	  rm -f $(TMPDIR)/mut_md_major.qnt; echo "FAIL: local-gc-during-major mutant escaped!"; exit 1; \
	else rm -f $(TMPDIR)/mut_md_major.qnt; echo "PASS [NEG-CAUGHT]: local nursery executed during concurrent major GC"; fi
	@echo "=== [NEG M5] CBMC mutant: local_tracer_visit_body omits VISITED_MAX conservative abort ==="
	@if $(CBMC) -DMUTANT_NO_VISITED_ABORT --bounds-check --unwind 20 modern-design/cbmc/generational_nursery_cbmc.c >/dev/null 2>&1; then \
	  echo "FAIL: MUTANT_NO_VISITED_ABORT escaped!"; exit 1; \
	else echo "PASS [NEG-CAUGHT]: MUTANT_NO_VISITED_ABORT"; fi
	@echo "=== [NEG M6] CBMC mutant: remset capacity doubling omits signed-overflow guard ==="
	@if $(CBMC) -DMUTANT_REMSET_CAP_OVERFLOW --signed-overflow-check --unwind 20 modern-design/cbmc/generational_nursery_cbmc.c >/dev/null 2>&1; then \
	  echo "FAIL: MUTANT_REMSET_CAP_OVERFLOW escaped!"; exit 1; \
	else echo "PASS [NEG-CAUGHT]: MUTANT_REMSET_CAP_OVERFLOW"; fi

verify-mutants: verify-mutants-official verify-mutants-modern-design
