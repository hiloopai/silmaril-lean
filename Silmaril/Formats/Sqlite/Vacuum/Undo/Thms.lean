module

public import Silmaril.Formats.Sqlite.Vacuum.Undo.Spec
import Silmaril.Proofs.Formats.Sqlite.Vacuum.Undo

/-! Facts about the bytes of a successfully encoded, active rollback journal.
Recovery, locking and filesystem synchronization are outside this contract. -/
public section
namespace Silmaril.Formats.Sqlite.Vacuum.Undo

/-- Every checksum sample is inside the payload and excludes byte zero. -/
theorem sample_bounds {i length : Nat}
    (hi : i ∈ List.range' 1 ((length - 1) / 200)) :
    0 < length - 200 * i ∧ length - 200 * i < length :=
  Silmaril.Proofs.Formats.Sqlite.Vacuum.Undo.sample_bounds hi

/-- The encoder accumulates the sampled bytes modulo 2^32, starting at the seed. -/
theorem checksum_eq_sum (nonce : UInt32) (p : File.View) :
    (checksum nonce p).toNat = sampledSum nonce p.materialize.toList :=
  Silmaril.Proofs.Formats.Sqlite.Vacuum.Undo.checksum_eq_sum nonce p

variable {source journal : Bytes} {sector : Nat} {nonce : UInt32} {db : File.Image}

/-- Success gives exact single-segment framing and one ordered record for
each physical source page, with its entire payload and decoded fields. -/
theorem encode_layout (h : encode? source sector nonce = some journal) :
    ∃ db, Layout source sector nonce journal db :=
  Silmaril.Proofs.Formats.Sqlite.Vacuum.Undo.encode_layout h

/-- Slot zero always contains the original first page, including its database header. -/
theorem Layout.page_one (l : Layout source sector nonce journal db) :
    RecordAt db sector nonce journal 0 :=
  l.records 0 l.count.1

/-- For a shorter candidate of byte length `cut`, the first partially or
fully removed source page and every subsequent page have complete records.
The candidate may use a different page size. -/
theorem Layout.truncated (l : Layout source sector nonce journal db) {cut : Nat}
    (h : cut < source.length) :
    let first := cut / db.header.pageSize
    first < db.pageCount ∧
      ∀ j < db.pageCount - first, RecordAt db sector nonce journal (first + j) :=
  Silmaril.Proofs.Formats.Sqlite.Vacuum.Undo.truncated l h

end Silmaril.Formats.Sqlite.Vacuum.Undo
