module

public import Silmaril.Cerberus.Bmc.Cat.GuardedRecurrence.Defs
import Silmaril.Cerberus.Bmc.Cat.Closure.Thms
import Mathlib.Logic.Relation

public section
namespace Silmaril.Cerberus.Bmc.Cat

private theorem guarded_iff {n : Nat} (s : Matrix n) (active : Fin n → Bool) (a b : Fin n) :
    (s.guard active).Holds a b ↔ active a = true ∧ active b = true ∧ s.Holds a b := by
  simp [Matrix.guard, Matrix.Holds, Bool.and_eq_true, and_assoc]

theorem strictRankProof {n m : Nat} (s : Matrix n) (active : Fin n → Bool) (rank : Fin n → Fin m) :
    s.checkStrictRank active rank = true ↔ ∀ a b, (s.guard active).Holds a b → rank a < rank b := by
  simp only [Matrix.checkStrictRank, List.all_eq_true, vertices, List.mem_ofFn, id_eq, Matrix.Holds,
    forall_exists_index, forall_apply_eq_imp_iff, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro h a b edge
    exact (h a b).resolve_left (by simp [edge])
  · intro h a b
    cases edge : s.guard active a b
    · exact Or.inl rfl
    · exact Or.inr (h a b edge)

theorem recurrenceClosureProof {n m : Nat} {h s : Matrix n} {active : Fin n → Bool}
    {rank : Fin n → Fin m} (a b : Fin n) (eqs : h.GuardedColumn s active b)
    (check : s.checkStrictRank active rank = true)
    (aa : active a = true) (ab : active b = true) :
    h.Holds a b ↔ (s.guard active).plus.Holds a b := by
  let t := (s.guard active).Holds
  have edge (x y) : t x y ↔ active x = true ∧ active y = true ∧ s.Holds x y := guarded_iff s active x y
  have lt := (strictRankProof s active rank).mp check
  rw [Matrix.plus_iff]
  constructor
  · revert aa
    refine (measure (fun x : Fin n => m - (rank x).val)).wf.induction
      (C := fun x => active x = true → h.Holds x b → Relation.TransGen t x b) a ?_
    intro x ih ax hx
    rcases (eqs x ax).mp hx with direct | ⟨k, ak, sk, hk⟩
    · exact .single ((edge x b).mpr ⟨ax, ab, direct⟩)
    · have xs := (edge x k).mpr ⟨ax, ak, sk⟩
      have down : m - (rank k).val < m - (rank x).val := by
        have step : (rank x).val < (rank k).val := lt x k xs
        have bound := (rank k).isLt
        omega
      exact Relation.TransGen.head xs (ih k down ak hk)
  · intro path
    refine Relation.TransGen.head_induction_on (motive := fun x _ => h.Holds x b) path ?_ ?_
    · intro x xb
      obtain ⟨ax, _, sx⟩ := (edge x b).mp xb
      exact (eqs x ax).mpr (.inl sx)
    · intro x k xk _ hk
      obtain ⟨ax, ak, sk⟩ := (edge x k).mp xk
      exact (eqs x ax).mpr (.inr ⟨k, ak, sk, hk⟩)

end Silmaril.Cerberus.Bmc.Cat
