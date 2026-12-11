module

public import Silmaril.Formats.Sqlite.Vacuum.Undo.Defs

/-! Single-segment DELETE journal produced by the offline undo encoder.
Offsets are zero-based. The declaration concerns the active journal
bytes in memory, before any file operation. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Vacuum.Undo

/-- SQLite's rollback checksum on payload bytes. Only positive offsets
`P - 200 * i` are sampled, starting at `i = 1`. -/
def sampledSum (nonce : UInt32) (payload : List UInt8) : Nat :=
  (nonce.toNat + ((List.range' 1 ((payload.length - 1) / 200)).map (fun i =>
    (payload[payload.length - 200 * i]?.getD 0).toNat)).sum) % 2^32

/-- Slot `k` holds page `k+1`, including the full reserved tail. -/
def RecordAt (db : File.Image) (sector : Nat) (nonce : UInt32) (journal : Bytes) (k : Nat) : Prop :=
  let size := db.header.pageSize
  let off := sector + k * (size + 8)
  let payload := (db.source.toList.drop (k * size)).take size
  let view := File.View.ofBytes journal
  ∃ p, db.page? (k + 1) = some p ∧ p.materialize.toList = payload ∧
    payload.length = size ∧ (checksum nonce p).toNat = sampledSum nonce payload ∧
    (journal.toList.drop off).take (size + 8) =
      File.Write.be 4 (k + 1) ++ payload ++ File.Write.be 4 (checksum nonce p).toNat ∧
    view.be? off 4 = some (k + 1) ∧
    view.be? (off + 4 + size) 4 = some (checksum nonce p).toNat

/-- The four-byte header words are the record count, seed, original
page count, sector size and page size. The count excludes both the
zero and all-ones sentinels. There is no candidate-length cutoff. -/
structure Layout (source : Bytes) (sector : Nat) (nonce : UInt32)
    (journal : Bytes) (db : File.Image) : Prop where
  parsed : File.parse? source = some db
  original : db.source = source
  rollback : db.header.readVersion = 1 ∧ db.header.writeVersion = 1
  geometry : File.validPageSize sector = true ∧ File.validPageSize db.header.pageSize = true
  count : 0 < db.pageCount ∧ db.pageCount < 4294967295 ∧ db.pageCount < db.header.lockPage
  complete : db.pageCount = db.physicalPageCount
  sourceSize : source.length = db.pageCount * db.header.pageSize
  headerBytes : journal.toList.take sector = (header db.pageCount db.header.pageSize sector nonce).toList
  active : journal.toList.take 8 = magic
  fields : [8, 12, 16, 20, 24].map (fun offset => (File.View.ofBytes journal).be? offset 4) =
    [db.pageCount, nonce.toNat, db.pageCount, sector, db.header.pageSize].map some
  records : ∀ k < db.pageCount, RecordAt db sector nonce journal k
  trailer : journal.toList.drop (sector + db.pageCount * (db.header.pageSize + 8)) = List.replicate 8 0
  length : journal.length = sector + db.pageCount * (db.header.pageSize + 8) + 8

end Silmaril.Formats.Sqlite.Vacuum.Undo
