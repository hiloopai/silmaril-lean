module

public import Silmaril.Formats.Linux.Pagemap.WordLayout.Defs
import Silmaril.Proofs.Formats.Linux.Pagemap.WordLayout

public section

namespace Silmaril.Formats.Linux.Pagemap

open Silmaril.Prelude

namespace WordLayout

universe u
variable {α : Type u}

/-- A word assembled from addressed bytes equals the packed read on the same bytes. -/
theorem groupWord_eq_readWord (order : ByteOrder) (readByte : Nat → Option UInt8)
    (source : KBytes) (wf : source.wf = true)
    (agrees : ∀ i < source.len, readByte i = source.toList[i]?) (offset : Nat)
    (fits : offset + 8 ≤ source.len) :
    groupWord order readByte offset = some (WordBytes.readWord order source offset) :=
  Proofs.Formats.Linux.Pagemap.WordLayout.groupWord_eq_readWord
    order readByte source wf agrees offset fits

/-- In-window lookup distinguishes an unavailable word from an available word, including zero.
Keys outside the exact record interval return `pastEnd`. -/
theorem group_lookup (order : ByteOrder) (length : Nat) (readByte : Nat → Option UInt8)
    (window : WordWindow) (decode : UInt64 → α) (key : Nat) :
    (group order length readByte window).map (fun layout => layout.lookup decode key) =
      (window.checkExtent length).map (fun _ =>
        if window.first ≤ key ∧ key - window.first < window.count then
          match groupWord order readByte (window.byteOffset (key - window.first)) with
          | some word => .occupied (decode word)
          | none => .vacant
        else .pastEnd) :=
  Proofs.Formats.Linux.Pagemap.WordLayout.group_lookup order length readByte window decode key

/-- A dense indexed byte view with the same extent and bytes as a well-formed `KBytes`
agrees with its parser on every record, including validation errors. -/
theorem group_records_eq_parseList (order : ByteOrder) (decode : UInt64 → α)
    (readByte : Nat → Option UInt8) (source : KBytes) (window : WordWindow)
    (wf : source.wf = true) (agrees : ∀ i < source.len, readByte i = source.toList[i]?) :
    (group order source.len readByte window).map (·.records decode) =
      (WordBytes.parseList order decode source window).map
        (fun table => ⟨table.first, table.records.map some⟩) :=
  Proofs.Formats.Linux.Pagemap.WordLayout.group_records_eq_parseList
    order decode readByte source window wf agrees

/-- The same byte view commutes with indexed lookup at any absolute key. -/
theorem group_lookup_eq_lookup (order : ByteOrder) (decode : UInt64 → α)
    (readByte : Nat → Option UInt8) (source : KBytes) (window : WordWindow) (key : Nat)
    (wf : source.wf = true) (agrees : ∀ i < source.len, readByte i = source.toList[i]?) :
    (group order source.len readByte window).map (fun layout => layout.lookup? decode key) =
      WordBytes.lookup order decode source window key :=
  Proofs.Formats.Linux.Pagemap.WordLayout.group_lookup_eq_lookup
    order decode readByte source window key wf agrees

end WordLayout

namespace ProcFile

/-- The grouping and packed paths give the same ordered records for each of the four files. -/
theorem wordRecords_eq_parseList (file : ProcFile) (order : ByteOrder) (capture : WordCapture)
    (wf : capture.bytes.wf = true) :
    (WordLayout.ofCapture order capture).map file.wordRecords =
      (file.parseList order capture).map (fun table => ⟨table.first, table.records.map some⟩) :=
  Proofs.Formats.Linux.Pagemap.WordLayout.ofCapture_records_eq_parseList file order capture wf

/-- The grouping and packed paths give the same result at each virtual page or PFN. -/
theorem lookupWords_eq_lookup (file : ProcFile) (order : ByteOrder) (capture : WordCapture)
    (key : file.Key) (wf : capture.bytes.wf = true) :
    (WordLayout.ofCapture order capture).map (fun layout => file.lookupWords? layout key) =
      file.lookup order capture key :=
  Proofs.Formats.Linux.Pagemap.WordLayout.ofCapture_lookup_eq_lookup file order capture key wf

end ProcFile

end Silmaril.Formats.Linux.Pagemap
