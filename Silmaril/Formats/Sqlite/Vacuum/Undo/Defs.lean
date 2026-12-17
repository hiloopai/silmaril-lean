module

public import Silmaril.Formats.Sqlite.File.Write.Defs

/-! # Rollback image for an offline SQLite rebuild

This encoder constructs one complete journal segment in memory. Its
records include every original page, even those beyond the new end of a
shrinking database. It never creates a journal or mutates a database.

Reference: SQLite 3.54.1, `readJournalHdr`, `pager_cksum`,
`pager_playback_one_page` and `readSuperJournal`. The differential
test in `tests/formats/sqlite-vacuum-undo` uses stock hot-journal
recovery on disposable copies.
-/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Vacuum.Undo

open Silmaril.Formats

def magic : List UInt8 := [0xd9, 0xd5, 0x05, 0xf9, 0x20, 0xa1, 0x63, 0xd7]

/-- Sample at offsets P-200, P-400, ... strictly above zero. The accumulator
wraps at 32 bits. This checksum is not a cryptographic authenticator. -/
def checksum (nonce : UInt32) (page : File.View) : UInt32 := Id.run do
  let mut sum := nonce
  for i in [1:(page.length - 1) / 200 + 1] do
    sum := sum + ((page.get? (page.length - 200 * i)).getD 0).toUInt32
  return sum

/-- A single segment with a fixed record count and the original page count.
The caller supplies the sector size and random checksum seed. -/
def header (count pageSize sector : Nat) (nonce : UInt32) : Bytes :=
  Bytes.ofList (magic ++
    [count, nonce.toNat, count, sector, pageSize].flatMap (File.Write.be 4) ++
    List.replicate (sector - 28) 0)

/-- Accept complete nonempty rollback images strictly below the pending-byte
page. No encoding, schema or tree interpretation is required. A zero trailer
prevents a final payload and checksum from mimicking a super-journal pointer.

The complete bytes include an active magic and record count. Publishing them
requires a separate lock, write ordering and synchronization protocol. -/
def encode? (source : Bytes) (sector : Nat) (nonce : UInt32) : Option Bytes := do
  let db ← File.parse? source
  guard (db.header.readVersion == 1 && db.header.writeVersion == 1)
  guard (db.pageCount == db.physicalPageCount && db.pageCount < db.header.lockPage)
  guard (File.validPageSize sector)
  let mut bytes := (header db.pageCount db.header.pageSize sector nonce).data
  for n in [1:db.pageCount + 1] do
    let page ← db.page? n
    let key := Bytes.ofList (File.Write.be 4 n)
    let sum := Bytes.ofList (File.Write.be 4 (checksum nonce page).toNat)
    bytes := bytes ++ key.data ++ page.materialize.data ++ sum.data
  pure ⟨bytes ++ (Bytes.ofList (List.replicate 8 0)).data⟩

end Silmaril.Formats.Sqlite.Vacuum.Undo
