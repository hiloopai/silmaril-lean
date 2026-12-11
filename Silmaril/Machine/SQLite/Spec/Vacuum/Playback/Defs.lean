module

public import Silmaril.Formats.Sqlite.Vacuum.Undo.Defs
public import Silmaril.Machine.SqliteVfs.Defs

/-! An in-memory model for the single active segment emitted by `Undo.encode?`.
No database parser, file operation or decision to start recovery. -/
@[expose] public section
namespace Silmaril.Machine.SQLite.Spec.Vacuum.Playback

open Silmaril.Formats Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Vacuum.Undo

/-- Model one successful overwrite using the page number read from the record.
This profile requires ascending consecutive records of full physical pages. -/
def step? (journal : Bytes) (sector size : Nat) (nonce : UInt32)
    (working : SqliteVfs.Bytes) (k : Nat) : Option SqliteVfs.Bytes := do
  let off := sector + k * (size + 8)
  let view := File.View.ofBytes journal
  let number ← view.be? off 4
  guard (number == k + 1)
  let page : Bytes := ⟨journal.data.extract (off + 4) (off + 4 + size)⟩
  let sum ← view.be? (off + 4 + size) 4
  guard (sum == (checksum nonce (File.View.ofBytes page)).toNat)
  return SqliteVfs.overwrite working ((number - 1) * size) page.toList

/-- Interpret only the encoder's fixed-count layout. The original count,
page size and sector come from the journal. The working bytes may be arbitrary.
Returning bytes does not establish the provenance of the journal. -/
def run? (journal working : Bytes) : Option Bytes := do
  let view := File.View.ofBytes journal
  let seed ← view.be? 12 4
  let count ← view.be? 16 4
  let sector ← view.be? 20 4
  let size ← view.be? 24 4
  let nonce := UInt32.ofNat seed
  let stop := sector + count * (size + 8)
  guard (File.validPageSize sector && File.validPageSize size && 0 < count && count < 0xffffffff)
  guard (journal.length == stop + 8)
  guard (journal.data.extract 0 sector == (header count size sector nonce).data)
  guard (journal.data.extract stop journal.length == (Bytes.replicate 8 0).data)
  let initial := SqliteVfs.resize working.toList (count * size)
  let restored ← (List.range count).foldlM (step? journal sector size nonce) initial
  return Bytes.ofList restored

end Silmaril.Machine.SQLite.Spec.Vacuum.Playback
