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
	@echo "=== [POS] Quint: shared_runtime_structures ==="
	$(QUINT) verify --invariant=inv_all --max-steps=10 quint/shared_runtime_structures.qnt
	@echo "=== [POS] Quint: lifecycle_memory_io_contracts ==="
	$(QUINT) verify --invariant=inv_all --max-steps=8 quint/lifecycle_memory_io_contracts.qnt
	@echo "=== [POS] Quint: interrupt_delivery_contracts ==="
	$(QUINT) verify --invariant=inv_all --max-steps=8 quint/interrupt_delivery_contracts.qnt

verify-cbmc:
	@echo "=== [POS] CBMC: smp_foundation_cbmc ==="
	$(CBMC) --signed-overflow-check --pointer-check --bounds-check --pointer-overflow-check cbmc/smp_foundation_cbmc.c
	@echo "=== [POS] CBMC: smp_lifecycle_cbmc ==="
	$(CBMC) --signed-overflow-check --pointer-check --bounds-check --pointer-overflow-check cbmc/smp_lifecycle_cbmc.c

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
	@echo "=== [NEG 10] Quint mutant: gcht rehash ignores live cursor pin ==="
	@sed 's/and (gcht_cursors == 0)/and true/' \
	  quint/shared_runtime_structures.qnt > $(TMPDIR)/mut_gcht.qnt
	@if $(QUINT) verify --invariant=inv_all --max-steps=4 $(TMPDIR)/mut_gcht.qnt >/dev/null 2>&1; then \
	  rm -f $(TMPDIR)/mut_gcht.qnt; echo "FAIL: gcht RW-lock mutant escaped!"; exit 1; \
	else rm -f $(TMPDIR)/mut_gcht.qnt; echo "PASS [NEG-CAUGHT]: gcht rehash vs live cursor"; fi
	@echo "=== [NEG 11] Quint mutant: will drain only pops local processor (strands P1) ==="
	@sed "s/p1_wills' = 0,/p1_wills' = p1_wills,/" \
	  quint/shared_runtime_structures.qnt > $(TMPDIR)/mut_will_strand.qnt
	@if $(QUINT) verify --invariant=inv_all --max-steps=4 $(TMPDIR)/mut_will_strand.qnt >/dev/null 2>&1; then \
	  rm -f $(TMPDIR)/mut_will_strand.qnt; echo "FAIL: stranded-will mutant escaped!"; exit 1; \
	else rm -f $(TMPDIR)/mut_will_strand.qnt; echo "PASS [NEG-CAUGHT]: stranded idle-processor will"; fi
	@echo "=== [NEG 12] Quint mutant: will finalization re-enters on nested INTR_GC ==="
	@sed 's/val skip_nested = true/val skip_nested = false/' \
	  quint/shared_runtime_structures.qnt > $(TMPDIR)/mut_will_reent.qnt
	@if $(QUINT) verify --invariant=inv_all --max-steps=4 $(TMPDIR)/mut_will_reent.qnt >/dev/null 2>&1; then \
	  rm -f $(TMPDIR)/mut_will_reent.qnt; echo "FAIL: will reentrancy mutant escaped!"; exit 1; \
	else rm -f $(TMPDIR)/mut_will_reent.qnt; echo "PASS [NEG-CAUGHT]: nested will finalization self-deadlock"; fi
	@echo "=== [NEG 13] Quint mutant: non-CAS registered-modules drops concurrent entry ==="
	@sed 's/val cas_ok = (mods_m1 == reg2_snap_m1)/val cas_ok = true/' \
	  quint/shared_runtime_structures.qnt > $(TMPDIR)/mut_mods.qnt
	@if $(QUINT) verify --invariant=inv_all --max-steps=6 $(TMPDIR)/mut_mods.qnt >/dev/null 2>&1; then \
	  rm -f $(TMPDIR)/mut_mods.qnt; echo "FAIL: registered-modules mutant escaped!"; exit 1; \
	else rm -f $(TMPDIR)/mut_mods.qnt; echo "PASS [NEG-CAUGHT]: unlocked registered-modules lost entry"; fi
	@echo "=== [NEG 14] Quint mutant: separate per-endpoint pipe mutexes ==="
	@sed 's/pipe_mutex == "none", \/\/ fixed: shares the SAME mutex as reader/true,/' \
	  quint/shared_runtime_structures.qnt > $(TMPDIR)/mut_pipe.qnt
	@if $(QUINT) verify --invariant=inv_all --max-steps=4 $(TMPDIR)/mut_pipe.qnt >/dev/null 2>&1; then \
	  rm -f $(TMPDIR)/mut_pipe.qnt; echo "FAIL: split-mutex pipe mutant escaped!"; exit 1; \
	else rm -f $(TMPDIR)/mut_pipe.qnt; echo "PASS [NEG-CAUGHT]: split-mutex pipe concurrent FIFO corruption"; fi
	@echo "=== [NEG 15] Quint mutant: priority-set leaks thread spinlock ==="
	@sed "s/prio_lock_held' = false,/prio_lock_held' = true,/" \
	  quint/lifecycle_memory_io_contracts.qnt > $(TMPDIR)/mut_prio.qnt
	@if $(QUINT) verify --invariant=inv_all --max-steps=4 $(TMPDIR)/mut_prio.qnt >/dev/null 2>&1; then \
	  rm -f $(TMPDIR)/mut_prio.qnt; echo "FAIL: priority lock-leak mutant escaped!"; exit 1; \
	else rm -f $(TMPDIR)/mut_prio.qnt; echo "PASS [NEG-CAUGHT]: priority-set leaked thread lock"; fi
	@echo "=== [NEG 16] Quint mutant: unbounded heap resize skips lower_bound_nb_sections ==="
	@sed 's/val clamped = if (base_calc < lower_bound) lower_bound else base_calc/val clamped = base_calc/' \
	  quint/lifecycle_memory_io_contracts.qnt > $(TMPDIR)/mut_resize.qnt
	@if $(QUINT) verify --invariant=inv_all --max-steps=4 $(TMPDIR)/mut_resize.qnt >/dev/null 2>&1; then \
	  rm -f $(TMPDIR)/mut_resize.qnt; echo "FAIL: resize floor mutant escaped!"; exit 1; \
	else rm -f $(TMPDIR)/mut_resize.qnt; echo "PASS [NEG-CAUGHT]: unbounded heap resize underflow"; fi
	@echo "=== [NEG 17] Quint mutant: os_condvar_select omits device_add_ref borrow ==="
	@sed "s/dev_refcount' = dev_refcount + 1,/dev_refcount' = dev_refcount,/" \
	  quint/lifecycle_memory_io_contracts.qnt > $(TMPDIR)/mut_select_uaf.qnt
	@if $(QUINT) verify --invariant=inv_all --max-steps=5 $(TMPDIR)/mut_select_uaf.qnt >/dev/null 2>&1; then \
	  rm -f $(TMPDIR)/mut_select_uaf.qnt; echo "FAIL: select UAF mutant escaped!"; exit 1; \
	else rm -f $(TMPDIR)/mut_select_uaf.qnt; echo "PASS [NEG-CAUGHT]: os_condvar_select concurrent close UAF"; fi
	@echo "=== [NEG 18] CBMC mutant: unguarded fdset write out-of-bounds ==="
	@if $(CBMC) -DMUTANT_FD_OOB --bounds-check cbmc/smp_lifecycle_cbmc.c >/dev/null 2>&1; then \
	  echo "FAIL: MUTANT_FD_OOB escaped!"; exit 1; \
	else echo "PASS [NEG-CAUGHT]: MUTANT_FD_OOB"; fi
	@echo "=== [NEG 19] Quint mutant: ticketlock without load-acquire allows stale queue read ==="
	@sed 's/val acquire_fence = true/val acquire_fence = false/' \
	  quint/lifecycle_memory_io_contracts.qnt > $(TMPDIR)/mut_ticketlock_acq.qnt
	@if $(QUINT) verify --invariant=inv_all --max-steps=4 $(TMPDIR)/mut_ticketlock_acq.qnt >/dev/null 2>&1; then \
	  rm -f $(TMPDIR)/mut_ticketlock_acq.qnt; echo "FAIL: ticketlock acquire mutant escaped!"; exit 1; \
	else rm -f $(TMPDIR)/mut_ticketlock_acq.qnt; echo "PASS [NEG-CAUGHT]: ticketlock missing load-acquire"; fi
	@echo "=== [NEG 20] Quint mutant: get_next_high_level_interrupt leaves stale next link ==="
	@sed 's/val detach_on_pop = true/val detach_on_pop = false/' \
	  quint/interrupt_delivery_contracts.qnt > $(TMPDIR)/mut_intr_detach.qnt
	@if $(QUINT) verify --invariant=inv_all --max-steps=6 $(TMPDIR)/mut_intr_detach.qnt >/dev/null 2>&1; then \
	  rm -f $(TMPDIR)/mut_intr_detach.qnt; echo "FAIL: stale interrupt next-link mutant escaped!"; exit 1; \
	else rm -f $(TMPDIR)/mut_intr_detach.qnt; echo "PASS [NEG-CAUGHT]: stale interrupt next-link aliasing"; fi
	@echo "=== [NEG 21] Quint mutant: get_next_high_level_interrupt omits INTR_OTHER re-arm ==="
	@sed 's/val rearm_when_more = true/val rearm_when_more = false/' \
	  quint/interrupt_delivery_contracts.qnt > $(TMPDIR)/mut_intr_rearm.qnt
	@if $(QUINT) verify --invariant=inv_all --max-steps=4 $(TMPDIR)/mut_intr_rearm.qnt >/dev/null 2>&1; then \
	  rm -f $(TMPDIR)/mut_intr_rearm.qnt; echo "FAIL: missing INTR_OTHER re-arm mutant escaped!"; exit 1; \
	else rm -f $(TMPDIR)/mut_intr_rearm.qnt; echo "PASS [NEG-CAUGHT]: stranded INTR_OTHER queue on non-local exit"; fi
	@echo "=== [NEG 22] Quint mutant: service_interrupts omits Dekker barrier after STACK_TRIP_OFF ==="
	@sed 's/val dekker_fence = true/val dekker_fence = false/' \
	  quint/interrupt_delivery_contracts.qnt > $(TMPDIR)/mut_intr_dekker.qnt
	@if $(QUINT) verify --invariant=inv_all --max-steps=6 $(TMPDIR)/mut_intr_dekker.qnt >/dev/null 2>&1; then \
	  rm -f $(TMPDIR)/mut_intr_dekker.qnt; echo "FAIL: Dekker barrier mutant escaped!"; exit 1; \
	else rm -f $(TMPDIR)/mut_intr_dekker.qnt; echo "PASS [NEG-CAUGHT]: lost stack_trip without Dekker barrier"; fi
	@echo "=== [NEG 23] Quint mutant: async ##thread-intr! raises on idle processor for terminated target ==="
	@sed 's/val async_safe_on_terminated = true/val async_safe_on_terminated = false/' \
	  quint/interrupt_delivery_contracts.qnt > $(TMPDIR)/mut_intr_async_idle.qnt
	@if $(QUINT) verify --invariant=inv_all --max-steps=4 $(TMPDIR)/mut_intr_async_idle.qnt >/dev/null 2>&1; then \
	  rm -f $(TMPDIR)/mut_intr_async_idle.qnt; echo "FAIL: async idle-processor raise mutant escaped!"; exit 1; \
	else rm -f $(TMPDIR)/mut_intr_async_idle.qnt; echo "PASS [NEG-CAUGHT]: idle-processor async raise on terminated target"; fi
	@echo "=== [NEG 24] Quint mutant: sync ##thread-intr! leaks owned result-mutex on target termination ==="
	@sed 's/val sync_uses_anonymous_lock = true/val sync_uses_anonymous_lock = false/' \
	  quint/interrupt_delivery_contracts.qnt > $(TMPDIR)/mut_intr_sync_leak.qnt
	@if $(QUINT) verify --invariant=inv_all --max-steps=4 $(TMPDIR)/mut_intr_sync_leak.qnt >/dev/null 2>&1; then \
	  rm -f $(TMPDIR)/mut_intr_sync_leak.qnt; echo "FAIL: sync result-mutex leak mutant escaped!"; exit 1; \
	else rm -f $(TMPDIR)/mut_intr_sync_leak.qnt; echo "PASS [NEG-CAUGHT]: sync result-mutex owner leak on abandon"; fi
