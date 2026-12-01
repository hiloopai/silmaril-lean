module

public import Silmaril.Formats.Linux.Pagemap.Index
public import Silmaril.Formats.Linux.Pagemap.WordBytesDefs
import Silmaril.Proofs.Formats.Linux.Pagemap.WordBytes

public section

namespace Silmaril.Formats.Linux.Pagemap

theorem WordWindow.check_eq_ok_iff (window : WordWindow) (source : KBytes) :
    window.check source = .ok () ↔ window.Valid source :=
  Proofs.Formats.Linux.Pagemap.check_eq_ok_iff window source

theorem WordWindow.word_fits {window : WordWindow} {source : KBytes} (valid : window.Valid source)
    {ordinal : Nat} (within : ordinal < window.count) :
    window.byteOffset ordinal + 8 ≤ source.len :=
  Proofs.Formats.Linux.Pagemap.word_fits valid within

namespace WordBytes

universe u
variable {α : Type u}

/-- The byte-order interpretation is independent of the tree's leaf boundaries. -/
theorem readWord_eq_spec (order : ByteOrder) (source : KBytes) (offset : Nat)
    (wf : source.wf = true) (fits : offset + 8 ≤ source.len) :
    readWord order source offset = wordSpec order ((source.toList.drop offset).take 8) :=
  Proofs.Formats.Linux.Pagemap.readWord_eq_spec order source offset wf fits

theorem parseList_eq_spec (order : ByteOrder) (decode : UInt64 → α) (source : KBytes)
    (window : WordWindow) (wf : source.wf = true) :
    parseList order decode source window = (window.check source).map
      (fun _ => listSpec order decode source.toList window) :=
  Proofs.Formats.Linux.Pagemap.parseList_eq_spec order decode source window wf

theorem parseArray_eq_spec (order : ByteOrder) (decode : UInt64 → α) (source : KBytes)
    (window : WordWindow) (wf : source.wf = true) :
    parseArray order decode source window = (window.check source).map
      (fun _ => ArrayTable.ofList (listSpec order decode source.toList window)) :=
  Proofs.Formats.Linux.Pagemap.parseArray_eq_spec order decode source window wf

theorem lookup_eq_parseArray (order : ByteOrder) (decode : UInt64 → α) (source : KBytes)
    (window : WordWindow) (key : Nat) :
    lookup order decode source window key =
      (parseArray order decode source window).map (·.lookup key) :=
  Proofs.Formats.Linux.Pagemap.lookup_eq_parseArray order decode source window key

theorem lookup_eq_parseTree (order : ByteOrder) (decode : UInt64 → α) (source : KBytes)
    (window : WordWindow) (key : Nat) :
    lookup order decode source window key = (parseTree order decode source window).map (·.lookup key) :=
  Proofs.Formats.Linux.Pagemap.lookup_eq_parseTree order decode source window key

theorem lookup_eq_spec (order : ByteOrder) (decode : UInt64 → α) (source : KBytes)
    (window : WordWindow) (key : Nat) (wf : source.wf = true) :
    lookup order decode source window key = (window.check source).map
      (fun _ => (listSpec order decode source.toList window).lookup key) :=
  Proofs.Formats.Linux.Pagemap.lookup_eq_spec order decode source window key wf

/-- A valid window returns a record exactly when all eight of its bytes are inside the window. -/
theorem lookup_eq_window (order : ByteOrder) (decode : UInt64 → α) (source : KBytes)
    (window : WordWindow) (key : Nat) (valid : window.Valid source) :
    lookup order decode source window key = .ok
      (if window.span.start ≤ 8 * key ∧ 8 * key + 8 ≤ window.span.stop then
        some (decode (readWord order source (8 * key - window.sourceBase))) else none) :=
  Proofs.Formats.Linux.Pagemap.lookup_eq_window order decode source window key valid

end WordBytes

end Silmaril.Formats.Linux.Pagemap
