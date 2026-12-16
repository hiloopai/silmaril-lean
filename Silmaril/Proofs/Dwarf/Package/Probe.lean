module

public import Silmaril.Dwarf.Package.Defs

public section
namespace Silmaril.Proofs.Dwarf.Package
open Silmaril.Dwarf.Package

private theorem hit_iff (table : Array Slot) (sig step k i row : Nat) :
    probeAux table sig step k i = some row ↔ Hit table sig step k i row := by
  constructor
  · induction k generalizing i with
    | zero => simp [probeAux]
    | succ k ih =>
      simp only [probeAux]
      split
      · simp
      · rename_i slot hs
        by_cases hr : slot.row = 0
        · simp [hr]
        by_cases he : slot.signature = sig
        · simp [hr, he]
          rintro rfl
          exact .found (by cases slot; simp_all) hr
        · simp [hr, he]
          exact fun h => .skip hs hr he (ih _ h)
  · intro h
    induction h <;> simp_all [probeAux]

theorem probe_iff (table : Array Slot) (sig row : Nat) :
    probe table sig = some row ↔
      Hit table sig ((sig / 2 ^ 32 % table.size) ||| 1) table.size (sig % table.size) row := by
  exact hit_iff ..

theorem probe_sound (table : Array Slot) (sig row : Nat) (h : probe table sig = some row) :
    row ≠ 0 ∧ ∃ i : Nat, table[i]? = some ⟨sig, row⟩ := by
  suffices ∀ step k i, Hit table sig step k i row → row ≠ 0 ∧ ∃ j : Nat, table[j]? = some ⟨sig, row⟩ by
    exact this _ _ _ ((probe_iff ..).mp h)
  clear h
  intro step k i hh
  induction hh with
  | found h hr => exact ⟨hr, _, h⟩
  | skip _ _ _ _ ih => exact ih

end Silmaril.Proofs.Dwarf.Package
end
