module

public import Silmaril.Logic.HOL4.FromLem.Names.Defs

public section

namespace Silmaril.Proofs.Logic.HOL4.FromLem

open Silmaril.Logic.HOL4 Silmaril.Logic.HOL4.FromLem Names

theorem index_key {k : Nat} (t : Names k) (i : Fin k) : t.index (t.key i) = some i := by
  cases eq : t.index (t.key i) with
  | none =>
      unfold index at eq
      exact False.elim (List.find?_eq_none.mp eq i (List.mem_finRange _) (by simp))
  | some j => exact congrArg some (t.inj (t.index_sound eq))

private theorem width_bound (thy : String) {used : List QName} {name : String}
    (h : QName.mk thy name ∈ used) : name.toList.length ≤ width thy used := by
  induction used with
  | nil => simp at h
  | cons q qs ih =>
      rcases List.mem_cons.mp h with e | h
      · subst q; simp [width, Nat.le_max_left]
      · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem fresh_spec (thy stem : String) (used : List QName) :
    (fresh thy used stem).thy = thy ∧ fresh thy used stem ∉ used := by
  unfold fresh
  split
  · refine ⟨rfl, fun h => ?_⟩
    have := width_bound thy h
    simp only [String.toList_ofList, List.length_append, List.length_replicate] at this
    omega
  · exact ⟨rfl, by assumption⟩

theorem keys_spec (thy : String) (used : List QName) (k : Nat) (stems : Fin k → String) :
    (∀ i, (keys thy used k stems i).thy = thy ∧ keys thy used k stems i ∉ used) ∧
      Function.Injective (keys thy used k stems) := by
  induction k generalizing used with
  | zero => exact ⟨fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
      let q := fresh thy used (stems 0)
      obtain ⟨spec, inj⟩ := ih (q :: used) (fun i => stems i.succ)
      constructor
      · intro i
        cases i using Fin.cases with
        | zero => exact fresh_spec thy _ used
        | succ j => exact ⟨(spec j).1, fun h => (spec j).2 (List.mem_cons_of_mem _ h)⟩
      · intro i j h
        cases i using Fin.cases <;> cases j using Fin.cases
        · rfl
        · exact ((spec _).2 (List.mem_cons.mpr (.inl h.symm))).elim
        · exact ((spec _).2 (List.mem_cons.mpr (.inl h))).elim
        · exact congrArg Fin.succ (inj h)

end Silmaril.Proofs.Logic.HOL4.FromLem
