// Finite-state interleaving model for dedicated copy leases and default-lease fallback.
module dedicated_copy_leases_interleaving {
  val use_lease_cas = true
  val enforce_capacity_cap = true
  val release_before_retire = true

  val TOTAL_CAP = 4

  var lease_owner: int       // 0=none, 1=worker1, 2=worker2
  var dedicated_bytes: int
  var free_bytes: int
  var buffer_retired: bool
  var default_leases: int
  var w1_pc: int             // 0=idle, 1=checked_free, 2=holding, 3=done
  var w2_pc: int
  var double_owner_bug: bool

  action init = all {
    lease_owner' = 0,
    dedicated_bytes' = 0,
    free_bytes' = TOTAL_CAP,
    buffer_retired' = false,
    default_leases' = 0,
    w1_pc' = 0,
    w2_pc' = 0,
    double_owner_bug' = false,
  }

  action w1_check = all {
    w1_pc == 0,
    not(buffer_retired),
    lease_owner == 0,
    w1_pc' = 1,
    lease_owner' = lease_owner, dedicated_bytes' = dedicated_bytes, free_bytes' = free_bytes,
    buffer_retired' = buffer_retired, default_leases' = default_leases,
    w2_pc' = w2_pc, double_owner_bug' = double_owner_bug,
  }

  action w1_claim = all {
    w1_pc == 1,
    not(buffer_retired),
    not(use_lease_cas) or lease_owner == 0,
    not(enforce_capacity_cap) or free_bytes >= 2,
    double_owner_bug' = (double_owner_bug or (lease_owner != 0)),
    lease_owner' = 1,
    dedicated_bytes' = dedicated_bytes + 2,
    free_bytes' = free_bytes - 2,
    w1_pc' = 2,
    buffer_retired' = buffer_retired, default_leases' = default_leases, w2_pc' = w2_pc,
  }

  action w1_release = all {
    w1_pc == 2,
    lease_owner == 1,
    lease_owner' = 0,
    dedicated_bytes' = 0,
    free_bytes' = TOTAL_CAP,
    w1_pc' = 3,
    buffer_retired' = buffer_retired, default_leases' = default_leases,
    w2_pc' = w2_pc, double_owner_bug' = double_owner_bug,
  }

  action w2_check = all {
    w2_pc == 0,
    not(buffer_retired),
    lease_owner == 0,
    w2_pc' = 1,
    lease_owner' = lease_owner, dedicated_bytes' = dedicated_bytes, free_bytes' = free_bytes,
    buffer_retired' = buffer_retired, default_leases' = default_leases,
    w1_pc' = w1_pc, double_owner_bug' = double_owner_bug,
  }

  action w2_claim_or_fallback = all {
    w2_pc == 1,
    not(buffer_retired),
    if (not(use_lease_cas) or lease_owner == 0) all {
      not(enforce_capacity_cap) or free_bytes >= 2,
      double_owner_bug' = (double_owner_bug or (lease_owner != 0)),
      lease_owner' = 2,
      dedicated_bytes' = dedicated_bytes + 2,
      free_bytes' = free_bytes - 2,
      default_leases' = default_leases,
      w2_pc' = 2,
    } else all {
      double_owner_bug' = double_owner_bug,
      lease_owner' = lease_owner,
      dedicated_bytes' = dedicated_bytes,
      free_bytes' = free_bytes,
      default_leases' = default_leases + 1,
      w2_pc' = 3,
    },
    buffer_retired' = buffer_retired, w1_pc' = w1_pc,
  }

  action burst_overcommit_claim = all {
    not(buffer_retired),
    lease_owner == 0,
    not(enforce_capacity_cap) or free_bytes >= 5,
    lease_owner' = 1,
    dedicated_bytes' = dedicated_bytes + 5,
    free_bytes' = free_bytes - 5,
    buffer_retired' = buffer_retired, default_leases' = default_leases,
    w1_pc' = w1_pc, w2_pc' = w2_pc, double_owner_bug' = double_owner_bug,
  }

  action w2_release = all {
    w2_pc == 2,
    lease_owner == 2,
    lease_owner' = 0,
    dedicated_bytes' = 0,
    free_bytes' = TOTAL_CAP,
    w2_pc' = 3,
    buffer_retired' = buffer_retired, default_leases' = default_leases,
    w1_pc' = w1_pc, double_owner_bug' = double_owner_bug,
  }

  action retire_buffer = all {
    not(buffer_retired),
    not(release_before_retire) or (lease_owner == 0 and dedicated_bytes == 0),
    buffer_retired' = true,
    lease_owner' = lease_owner, dedicated_bytes' = dedicated_bytes, free_bytes' = free_bytes,
    default_leases' = default_leases, w1_pc' = w1_pc, w2_pc' = w2_pc,
    double_owner_bug' = double_owner_bug,
  }

  action stutter = all {
    lease_owner' = lease_owner, dedicated_bytes' = dedicated_bytes, free_bytes' = free_bytes,
    buffer_retired' = buffer_retired, default_leases' = default_leases,
    w1_pc' = w1_pc, w2_pc' = w2_pc, double_owner_bug' = double_owner_bug,
  }

  action step = any {
    w1_check, w1_claim, w1_release,
    w2_check, w2_claim_or_fallback, w2_release,
    burst_overcommit_claim, retire_buffer, stutter,
  }

  val inv_all = and {
    not(double_owner_bug),
    dedicated_bytes >= 0 and free_bytes >= 0,
    dedicated_bytes + free_bytes == TOTAL_CAP,
    buffer_retired implies (lease_owner == 0 and dedicated_bytes == 0),
  }
}
