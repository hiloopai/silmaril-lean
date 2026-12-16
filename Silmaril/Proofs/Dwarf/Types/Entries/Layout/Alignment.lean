module

public import Silmaril.Dwarf.Types.Entries.Layout.Alignment

public section
namespace Silmaril.Proofs.Dwarf.Types.Entries.Layout

open Silmaril.Dwarf Silmaril.Dwarf.Types.Entries Silmaril.Dwarf.Types.Entries.Layout

theorem reports (d : Info.Target) (fallback : Nat) (a : Alignment) :
    alignment? d fallback = some a ↔ a.Reports d fallback := by
  cases h : d.die.attribute 0x88 with
  | none => cases a <;> simp [alignment?, constant?, h, Alignment.Reports] <;> grind
  | some b =>
    rcases b with ⟨name, form, n | (n | n) | bs⟩ <;>
    cases hv : d.owner.header.version <;>
      cases a <;> simp [alignment?, constant?, version, hv, h, Alignment.Reports,
        guard, bind, Option.bind_eq_some_iff] <;> grind

end Silmaril.Proofs.Dwarf.Types.Entries.Layout
