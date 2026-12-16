module

public import Silmaril.Dwarf.Types.Entries.Layout.Defs
import Silmaril.Proofs.Dwarf.Types.Entries.Layout.Alignment

/-! # Alignment evidence and static layout correspondence -/

public section
namespace Silmaril.Dwarf.Types.Entries.Layout

/-- Inference requires absence. A declaration is exactly a positive DWARF 5 constant. -/
theorem alignment?_iff (d : Info.Target) (fallback : Nat) (a : Alignment) :
    alignment? d fallback = some a ↔ a.Reports d fallback :=
  Proofs.Dwarf.Types.Entries.Layout.reports d fallback a

/-- Every aligned instance places the subobject at an address satisfying both requirements. -/
theorem Compatible.address {parent offset required natural addr : Nat}
    (h : Compatible parent offset required natural) (ha : parent ∣ addr) :
    required ∣ addr + offset ∧ natural ∣ addr + offset := by
  have hd := Nat.dvd_add (Nat.dvd_trans h.2.2.1 ha) h.2.2.2.1
  exact ⟨hd, Nat.dvd_trans h.2.2.2.2 hd⟩

end Silmaril.Dwarf.Types.Entries.Layout
