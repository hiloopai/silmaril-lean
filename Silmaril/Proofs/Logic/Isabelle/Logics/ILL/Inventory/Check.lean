module

public import Silmaril.Logic.Isabelle.Logics.ILL.Inventory.Defs

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.ILL.Inventory

open Silmaril.Logic.Isabelle.Logics.ILL
open Inventory

private theorem banged_iff (p : Formula) : banged p = true ↔ ∃ a, p = .bang a := by
  cases p <;> simp [banged]

theorem check_iff (j : Judgment) : check j = true ↔ ∀ p, observes p j := by
  cases j with
  | seq => simp [check, observes]
  | prom =>
    simp only [check, List.all_eq_true, banged_iff, observes]
    exact ⟨fun h _ => h, fun h => h .zero⟩
  | ctx f g =>
    simp only [check, List.all_eq_true, Bool.or_eq_true, banged_iff, decide_eq_true_eq,
      observes, accounts]
    constructor
    · intro h p hp
      by_cases hm : p ∈ f ++ g
      · exact (h p hm).resolve_left (fun ⟨a, ha⟩ => hp a ha)
      · have hf := List.count_eq_zero.mpr (fun hi => hm (List.mem_append_left _ hi))
        have hg := List.count_eq_zero.mpr (fun hi => hm (List.mem_append_right _ hi))
        simp [hf, hg]
    · intro h p _
      by_cases hp : Plain p
      · exact Or.inr (h p hp)
      · exact Or.inl (by simpa [Plain] using hp)

end Silmaril.Proofs.Logic.Isabelle.Logics.ILL.Inventory
