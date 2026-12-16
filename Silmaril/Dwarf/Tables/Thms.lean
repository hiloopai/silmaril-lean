module

public import Silmaril.Dwarf.Tables.Defs
import Silmaril.Proofs.Dwarf.Tables.Layout

/-! # Contiguous coverage and consistent offset widths -/

public section
namespace Silmaril.Dwarf.Tables
open Wire

theorem contiguous_iff (size : Nat) (tables : List Extent) :
    contiguous size tables = true ↔ Tiling 0 size tables :=
  Silmaril.Proofs.Dwarf.Tables.contiguous_iff size tables

theorem coverage (size : Nat) (tables : List Extent) (h : contiguous size tables = true) (i : Nat) :
    (tables.filter (·.contains i)).length = if i < size then 1 else 0 :=
  Silmaril.Proofs.Dwarf.Tables.coverage size tables h i

theorem consistent_iff (unit : Format) (referenced : List Format) :
    consistent unit referenced = true ↔ ∀ f ∈ referenced, f.offsetSize = unit.offsetSize :=
  Silmaril.Proofs.Dwarf.Tables.consistent_iff unit referenced

end Silmaril.Dwarf.Tables
end
