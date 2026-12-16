module

public import Silmaril.Dwarf.Package.Defs
public import Silmaril.Dwarf.Package.Partitions.Thms
import Silmaril.Proofs.Dwarf.Package.Probe
import Silmaril.Proofs.Dwarf.Package.Select

/-! # Package selection and independent byte validation -/

public section
namespace Silmaril.Dwarf.Package
open Wire

theorem candidates_iff (es : List Entry) (sig : Nat) (s : Section) (x : Entry) :
    x ∈ candidates es sig s ↔ x ∈ es ∧ x.signature = sig ∧ x.start.sectionId = s :=
  Silmaril.Proofs.Dwarf.Package.candidates_iff es sig s x

theorem absent_iff (sections : Section → Option ByteArray) (es : List Entry)
    (sig : Nat) (s : Section) :
    select sections es sig s = .ok none ↔ candidates es sig s = [] :=
  Silmaril.Proofs.Dwarf.Package.absent_iff sections es sig s

theorem select_iff (sections : Section → Option ByteArray) (es : List Entry)
    (sig : Nat) (s : Section) (body : Cursor) :
    select sections es sig s = .ok (some body) ↔
      ∃ x, candidates es sig s = [x] ∧ Cell sections x body :=
  Silmaril.Proofs.Dwarf.Package.select_iff sections es sig s body

theorem matchesBytes_iff (sections : Section → Option ByteArray) (es : List Entry)
    (sig : Nat) (s : Section) (expected : List UInt8) :
    matchesBytes sections es sig s expected = .ok true ↔
      ∃ body x, candidates es sig s = [x] ∧ Cell sections x body ∧ body.bytes = expected :=
  Silmaril.Proofs.Dwarf.Package.matchesBytes_iff sections es sig s expected

theorem probe_iff (table : Array Slot) (sig row : Nat) :
    probe table sig = some row ↔
      Hit table sig ((sig / 2 ^ 32 % table.size) ||| 1) table.size (sig % table.size) row :=
  Silmaril.Proofs.Dwarf.Package.probe_iff table sig row

theorem probe_sound (table : Array Slot) (sig row : Nat) (h : probe table sig = some row) :
    row ≠ 0 ∧ ∃ i : Nat, table[i]? = some ⟨sig, row⟩ :=
  Silmaril.Proofs.Dwarf.Package.probe_sound table sig row h

end Silmaril.Dwarf.Package
end
