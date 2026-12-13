// Finite-state interleaving model for emission view freeze and node storage authority transfer.
module emission_view_storage_interleaving {
  val require_view_freeze_before_transfer = true
  val block_emit_after_freeze = true
  val wait_readers_before_reclaim = true

  val CAP = 3

  var written: int
  var committed: int
  var view_frozen: bool
  var readers: int
  var authority_transferred: bool
  var storage_reclaimed: bool
  var reader_uaf_bug: bool

  action init = all {
    written' = 0,
    committed' = 0,
    view_frozen' = false,
    readers' = 0,
    authority_transferred' = false,
    storage_reclaimed' = false,
    reader_uaf_bug' = false,
  }

  action emit_byte = all {
    not(block_emit_after_freeze) or not(view_frozen),
    written < CAP,
    written' = written + 1,
    committed' = committed, view_frozen' = view_frozen, readers' = readers,
    authority_transferred' = authority_transferred, storage_reclaimed' = storage_reclaimed,
    reader_uaf_bug' = reader_uaf_bug,
  }

  action commit_window = all {
    committed < written,
    committed' = written,
    written' = written, view_frozen' = view_frozen, readers' = readers,
    authority_transferred' = authority_transferred, storage_reclaimed' = storage_reclaimed,
    reader_uaf_bug' = reader_uaf_bug,
  }

  action freeze_view = all {
    not(view_frozen),
    view_frozen' = true,
    committed' = written,
    written' = written, readers' = readers,
    authority_transferred' = authority_transferred, storage_reclaimed' = storage_reclaimed,
    reader_uaf_bug' = reader_uaf_bug,
  }

  action reader_enter = all {
    not(storage_reclaimed),
    readers < 2,
    readers' = readers + 1,
    written' = written, committed' = committed, view_frozen' = view_frozen,
    authority_transferred' = authority_transferred, storage_reclaimed' = storage_reclaimed,
    reader_uaf_bug' = reader_uaf_bug,
  }

  action reader_exit = all {
    readers > 0,
    reader_uaf_bug' = (reader_uaf_bug or storage_reclaimed),
    readers' = readers - 1,
    written' = written, committed' = committed, view_frozen' = view_frozen,
    authority_transferred' = authority_transferred, storage_reclaimed' = storage_reclaimed,
  }

  action transfer_authority = all {
    not(authority_transferred),
    not(require_view_freeze_before_transfer) or (view_frozen and committed == written),
    authority_transferred' = true,
    written' = written, committed' = committed, view_frozen' = view_frozen,
    readers' = readers, storage_reclaimed' = storage_reclaimed, reader_uaf_bug' = reader_uaf_bug,
  }

  action reclaim_storage = all {
    authority_transferred,
    not(storage_reclaimed),
    not(wait_readers_before_reclaim) or readers == 0,
    storage_reclaimed' = true,
    reader_uaf_bug' = (reader_uaf_bug or readers > 0),
    written' = written, committed' = committed, view_frozen' = view_frozen,
    readers' = readers, authority_transferred' = authority_transferred,
  }

  action stutter = all {
    written' = written, committed' = committed, view_frozen' = view_frozen,
    readers' = readers, authority_transferred' = authority_transferred,
    storage_reclaimed' = storage_reclaimed, reader_uaf_bug' = reader_uaf_bug,
  }

  action step = any {
    emit_byte, commit_window, freeze_view, reader_enter, reader_exit,
    transfer_authority, reclaim_storage, stutter,
  }

  val inv_all = and {
    committed <= written and written <= CAP,
    authority_transferred implies (view_frozen and committed == written),
    storage_reclaimed implies (authority_transferred and readers == 0),
    not(reader_uaf_bug),
  }
}
