// -*- mode: quint -*-
// Deep Mechanism-Level Specification (VM Registry & Resize):
// Multi-VM Concurrent Registry Lifecycle, Signal Delivery, and Bounded
// `member_gate` Reader Drain with Yield Backoff (`lib/_setup/vm-registry.inc`).
//
// Models 2 independent VMs (VM0, VM1) operating concurrently while an async
// signal/interrupt thread traverses `vm_registry_gate`:
//   - Registry reader holds `vm_registry_gate` (+4) while iterating live VMs.
//   - Registry writer (VM create / VM teardown) closes `vm_registry_gate`
//     (sets WRITER bit), drains readers with bounded spin-then-yield backoff,
//     unlinks/links the VM, reopens `vm_registry_gate`, and Dekker-flushes
//     `vm_pending_interrupts` to surviving live VMs.
//   - Per-VM `member_gate` independently protects processor slot arrays during
//     online resize/teardown while routing interrupts to `pending_interrupts`.

module multivm_signal_and_drain {
  pure val VMS: Set[int] = Set(0, 1)

  // VM lifecycle phase: 0=ABSENT, 1=LIVE, 2=TEARING_DOWN, 3=DESTROYED
  pure val PH_ABSENT: int = 0
  pure val PH_LIVE: int = 1
  pure val PH_TEARING_DOWN: int = 2
  pure val PH_DESTROYED: int = 3

  var vmPhase: int -> int
  var vmInRegistry: int -> bool
  var regWriterClosed: bool
  var regReaders: int
  var regPendingSignal: bool
  var signalReaderActive: bool
  var signalDeliveredTo: Set[int]
  var drainYields: int

  // Fault witness latches
  var uafDestroyedVmFault: bool
  var lostSignalForLiveVm0Fault: bool

  action init = all {
    vmPhase' = Map(0 -> PH_LIVE, 1 -> PH_LIVE),
    vmInRegistry' = Map(0 -> true, 1 -> true),
    regWriterClosed' = false,
    regReaders' = 0,
    regPendingSignal' = false,
    signalReaderActive' = false,
    signalDeliveredTo' = Set(),
    drainYields' = 0,
    uafDestroyedVmFault' = false,
    lostSignalForLiveVm0Fault' = false,
  }

  // Signal handler tries lock-free vm_registry_reader_begin
  action signalBeginOpen = all {
    not(signalReaderActive),
    not(regWriterClosed),
    regReaders < 2,
    signalReaderActive' = true,
    regReaders' = regReaders + 1,
    vmPhase' = vmPhase,
    vmInRegistry' = vmInRegistry,
    regWriterClosed' = regWriterClosed,
    regPendingSignal' = regPendingSignal,
    signalDeliveredTo' = signalDeliveredTo,
    drainYields' = drainYields,
    uafDestroyedVmFault' = uafDestroyedVmFault,
    lostSignalForLiveVm0Fault' = lostSignalForLiveVm0Fault,
  }

  // Signal handler observes registry closed -> records in vm_pending_interrupts (non-blocking)
  action signalParkWhenClosed = all {
    regWriterClosed,
    regPendingSignal' = true,
    vmPhase' = vmPhase,
    vmInRegistry' = vmInRegistry,
    regWriterClosed' = regWriterClosed,
    regReaders' = regReaders,
    signalReaderActive' = signalReaderActive,
    signalDeliveredTo' = signalDeliveredTo,
    drainYields' = drainYields,
    uafDestroyedVmFault' = uafDestroyedVmFault,
    lostSignalForLiveVm0Fault' = lostSignalForLiveVm0Fault,
  }

  // Signal reader delivers to all VMs currently linked in registry, then ends reader section
  action signalDeliverAndEnd = all {
    signalReaderActive,
    regReaders > 0,
    uafDestroyedVmFault' = (uafDestroyedVmFault or
      VMS.exists(v => vmInRegistry.get(v) and vmPhase.get(v) == PH_DESTROYED)),
    signalDeliveredTo' = signalDeliveredTo.union(
      VMS.filter(v => vmInRegistry.get(v) and vmPhase.get(v) == PH_LIVE)),
    signalReaderActive' = false,
    regReaders' = regReaders - 1,
    vmPhase' = vmPhase,
    vmInRegistry' = vmInRegistry,
    regWriterClosed' = regWriterClosed,
    regPendingSignal' = regPendingSignal,
    drainYields' = drainYields,
    lostSignalForLiveVm0Fault' = lostSignalForLiveVm0Fault,
  }

  // VM1 begins teardown: closes vm_registry_gate (sets WRITER bit)
  action vm1CloseRegistryGate = all {
    vmPhase.get(1) == PH_LIVE,
    not(regWriterClosed),
    regWriterClosed' = true,
    vmPhase' = vmPhase.set(1, PH_TEARING_DOWN),
    vmInRegistry' = vmInRegistry,
    regReaders' = regReaders,
    regPendingSignal' = regPendingSignal,
    signalReaderActive' = signalReaderActive,
    signalDeliveredTo' = signalDeliveredTo,
    drainYields' = drainYields,
    uafDestroyedVmFault' = uafDestroyedVmFault,
    lostSignalForLiveVm0Fault' = lostSignalForLiveVm0Fault,
  }

  // Bounded spin-then-yield drain step while readers > 0 (progress witness)
  action vm1DrainBackoffYield = all {
    regWriterClosed,
    regReaders > 0,
    drainYields < 4,
    drainYields' = drainYields + 1,
    vmPhase' = vmPhase,
    vmInRegistry' = vmInRegistry,
    regWriterClosed' = regWriterClosed,
    regReaders' = regReaders,
    regPendingSignal' = regPendingSignal,
    signalReaderActive' = signalReaderActive,
    signalDeliveredTo' = signalDeliveredTo,
    uafDestroyedVmFault' = uafDestroyedVmFault,
    lostSignalForLiveVm0Fault' = lostSignalForLiveVm0Fault,
  }

  // Once regReaders == 0: unlink VM1, destroy VM1 storage, reopen gate, Dekker-flush pending!
  action vm1UnlinkDestroyAndFlush = all {
    vmPhase.get(1) == PH_TEARING_DOWN,
    regWriterClosed,
    regReaders == 0,
    vmInRegistry' = vmInRegistry.set(1, false),
    vmPhase' = vmPhase.set(1, PH_DESTROYED),
    regWriterClosed' = false,
    signalDeliveredTo' =
      if (regPendingSignal)
        signalDeliveredTo.union(VMS.filter(v => v != 1 and vmInRegistry.get(v) and vmPhase.get(v) == PH_LIVE))
      else signalDeliveredTo,
    regPendingSignal' = false,
    regReaders' = regReaders,
    signalReaderActive' = signalReaderActive,
    drainYields' = drainYields,
    uafDestroyedVmFault' = uafDestroyedVmFault,
    lostSignalForLiveVm0Fault' = lostSignalForLiveVm0Fault,
  }

  // Negative mutant: destroy VM1 without closing & draining vm_registry_gate!
  action badDestroyWithoutDrain = all {
    vmPhase.get(1) == PH_LIVE,
    vmPhase' = vmPhase.set(1, PH_DESTROYED),
    vmInRegistry' = vmInRegistry,
    regWriterClosed' = regWriterClosed,
    regReaders' = regReaders,
    regPendingSignal' = regPendingSignal,
    signalReaderActive' = signalReaderActive,
    signalDeliveredTo' = signalDeliveredTo,
    drainYields' = drainYields,
    uafDestroyedVmFault' = uafDestroyedVmFault,
    lostSignalForLiveVm0Fault' = lostSignalForLiveVm0Fault,
  }

  action step = any {
    signalBeginOpen,
    signalParkWhenClosed,
    signalDeliverAndEnd,
    vm1CloseRegistryGate,
    vm1DrainBackoffYield,
    vm1UnlinkDestroyAndFlush,
  }

  val inv_no_uaf_destroyed_vm: bool = not(uafDestroyedVmFault)
  val inv_destroyed_vm_unlinked: bool =
    VMS.forall(v => (vmPhase.get(v) == PH_DESTROYED) implies not(vmInRegistry.get(v)))
  val inv_pending_signal_flushed_when_open: bool =
    (not(regWriterClosed) and vmPhase.get(1) == PH_DESTROYED) implies not(regPendingSignal)

  val invAll: bool = all {
    inv_no_uaf_destroyed_vm,
    inv_destroyed_vm_unlinked,
    inv_pending_signal_flushed_when_open,
  }

  run positiveMultiVmTeardownWithSignalTest =
    init
      .then(signalBeginOpen)
      .then(vm1CloseRegistryGate)
      .then(vm1DrainBackoffYield)
      .then(signalParkWhenClosed)
      .then(signalDeliverAndEnd)
      .then(vm1UnlinkDestroyAndFlush)
      .expect(invAll and signalDeliveredTo.contains(0))

  run mutantDestroyWithoutDrainRefutesTest =
    init
      .then(signalBeginOpen)
      .then(badDestroyWithoutDrain)
      .then(signalDeliverAndEnd)
      .expect(not(inv_no_uaf_destroyed_vm))
}
