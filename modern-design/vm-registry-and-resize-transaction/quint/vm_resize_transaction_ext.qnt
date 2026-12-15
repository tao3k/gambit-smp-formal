// Auto-generated via LeanPoo.Quint.Loader (common/lean/QuintSystemsExtensions.lean)

module vm_resize_transaction_ext {
  import vm_resize_transaction.* from "./vm_resize_transaction"

  action stepNeg_early_publish = any { step, earlyPublish }
  action stepNeg_drop_request_root = any { step, dropRequestRoot }

  run redTeamEarlyPublishKilledTest =
    init
      .then(earlyPublish)
      .expect(not(invSafe))

  run redTeamDropRequestRootKilledTest =
    init
      .then(dropRequestRoot)
      .expect(not(invSafe))

  run safeResizeRequestAllocationFailureTest =
    init
      .then(request)
      .then(allocationFailure)
      .expect(invSafe)
}
