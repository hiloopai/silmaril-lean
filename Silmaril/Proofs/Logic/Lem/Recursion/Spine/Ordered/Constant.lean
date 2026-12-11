module

public import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Terms

public section

namespace Silmaril.Logic.Lem.Recursion.Spine.Ordered.Proofs
open Core

theorem constant_implements {F : Fragment} {n : Nat} {a t : Ty n} (p : Focus a t) (u : Term F (one t) t)
    (q : Compiled (constant p u)) (data : Hom Data.fragment F) (lists : Hom Lists.fragment F) :
    (constant p u).Implements data lists q.base := by
  intro I M _ _ v
  have ev (δ : TyEnv n) (xs : List (Val δ a)) : (constant p u).value (M.sum v) δ xs = q.base.value M δ := by
    have base := q.nil
    change _ = bindSelf u at base
    cases xs <;> simp only [Arms.value, constant, weaken_eval, ← base, Term.value, Term.eval_map] <;> rfl
  constructor
  · intro h
    funext _ sym δ
    cases sym
    apply p.at_ext
    intro xs
    have hx := h δ xs
    rw [ev] at hx
    exact hx
  · rintro rfl δ xs
    rw [ev]
    exact p.at_refl _ _

end Silmaril.Logic.Lem.Recursion.Spine.Ordered.Proofs
