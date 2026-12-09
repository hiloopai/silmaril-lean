module

public import Silmaril.Formats.Linux.Pagemap.Capture.Defs
import Silmaril.Proofs.Formats.Linux.Pagemap.Capture

public section

namespace Silmaril.Formats.Linux.Pagemap

namespace ProcFile

theorem parseList_eq_spec (file : ProcFile) (order : ByteOrder) (capture : WordCapture)
    (wf : capture.bytes.wf = true) :
    file.parseList order capture = (capture.window.check capture.bytes).map
      (fun _ => WordBytes.listSpec order file.decode capture.bytes.toList capture.window) :=
  WordBytes.parseList_eq_spec order file.decode capture.bytes capture.window wf

theorem lookup_eq_window (file : ProcFile) (order : ByteOrder) (capture : WordCapture)
    (key : file.Key) (valid : capture.window.Valid capture.bytes) :
    file.lookup order capture key = .ok
      (if capture.window.span.start ≤ 8 * file.keyNumber key ∧
          8 * file.keyNumber key + 8 ≤ capture.window.span.stop then
        some (file.decode (WordBytes.readWord order capture.bytes
          (8 * file.keyNumber key - capture.window.sourceBase))) else none) :=
  WordBytes.lookup_eq_window order file.decode capture.bytes capture.window (file.keyNumber key) valid

theorem parseTree_toList (file : ProcFile) (order : ByteOrder) (capture : WordCapture) :
    (file.parseTree order capture).map TreeTable.toList = file.parseList order capture := by
  unfold parseTree parseList WordBytes.parseTree WordBytes.parseList
  cases WordBytes.parseArray order file.decode capture.bytes capture.window <;> simp [Except.map]

theorem lookup_eq_parseTree (file : ProcFile) (order : ByteOrder) (capture : WordCapture)
    (key : file.Key) :
    file.lookup order capture key =
      (file.parseTree order capture).map (·.lookup (file.keyNumber key)) :=
  WordBytes.lookup_eq_parseTree order file.decode capture.bytes capture.window (file.keyNumber key)

theorem lookup_eq_parseMap (file : ProcFile) (order : ByteOrder) (capture : WordCapture)
    (key : file.Key) :
    file.lookup order capture key = (file.parseMap order capture).map (· key) := by
  unfold lookup parseMap parseArray
  rw [WordBytes.lookup_eq_parseArray]
  cases WordBytes.parseArray order file.decode capture.bytes capture.window <;> rfl

/-- A successful sparse capture agrees at each key with the direct lookup of
a window covering that key. -/
theorem lookup_parseWindows_eq_some_iff (file : ProcFile) (order : ByteOrder)
    (captures : List WordCapture) (index : WindowIndex file.Record)
    (parsed : file.parseWindows order captures = .ok index) (key : file.Key) (value : file.Record) :
    index.lookup (file.keyNumber key) = some value ↔
      ∃ capture ∈ captures, file.lookup order capture key = .ok (some value) :=
  Proofs.Formats.Linux.Pagemap.parseWindows_lookup_eq_some_iff file order captures index parsed key value

end ProcFile

namespace WindowIndex

variable {α : Type}

theorem lookup_eq_some_iff (index : WindowIndex α) (key : Nat) (value : α) :
    index.lookup key = some value ↔
      ∃ table ∈ index.windows, table.lookup key = some value :=
  Proofs.Formats.Linux.Pagemap.windowLookup_eq_some_iff index key value

/-- A key in a gap, below the first window, or past the final window has no record. -/
theorem lookup_eq_none_iff (index : WindowIndex α) (key : Nat) :
    index.lookup key = none ↔
      ∀ table ∈ index.windows, key < table.first ∨ stop table ≤ key :=
  Proofs.Formats.Linux.Pagemap.windowLookup_eq_none_iff index key

end WindowIndex

end Silmaril.Formats.Linux.Pagemap
