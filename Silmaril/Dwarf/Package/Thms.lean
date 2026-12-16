module

public import Silmaril.Dwarf.Package.Defs
import Silmaril.Proofs.Dwarf.Package.Probe

/-! # Package selection and independent byte validation -/

public section
namespace Silmaril.Dwarf.Package
open Wire

theorem probe_iff (table : Array Slot) (sig row : Nat) :
    probe table sig = some row ↔
      Hit table sig ((sig / 2 ^ 32 % table.size) ||| 1) table.size (sig % table.size) row :=
  Silmaril.Proofs.Dwarf.Package.probe_iff table sig row

theorem probe_sound (table : Array Slot) (sig row : Nat) (h : probe table sig = some row) :
    row ≠ 0 ∧ ∃ i : Nat, table[i]? = some ⟨sig, row⟩ :=
  Silmaril.Proofs.Dwarf.Package.probe_sound table sig row h

end Silmaril.Dwarf.Package
end
