module

public import Silmaril.SSA.HeapLocal.Power.Thms

public section

namespace Silmaril.SSA.HeapLocal.Algebra.Proofs

open _root_.SSA HeapSlice CategoryTheory
variable {A H : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H] {b : Bool}
  {X Y Z W : Alg A H b} {U V : Family A H}

theorem apply_effect (u : Arr b U V) (k : Hom V (homBase Y Z)) :
    applyHom Y Z (u.comp ((map b k).comp (homAct Y Z))) =
      pull Z (rctx u Y.A) (applyHom Y Z k) := by
  change applyHom Y Z ((kc u (ret b k)).comp (homAct Y Z)) = _
  rw [apply_action, rctx_kc, pull_comp, rctx_ret, pull_ret]
  rfl

theorem hom_unit (Y Z : Alg A H b) :
    (HeapLocal.unit b (homBase Y Z)).comp (homAct Y Z) = Hom.id (homBase Y Z) := by
  apply applyHom_injective Y Z
  rw [apply_action, rctx_unit]
  exact pull_ret Z (Hom.id _) _

theorem hom_assoc (Y Z : Alg A H b) :
    (extend (Hom.id (T b (homBase Y Z)))).comp (homAct Y Z) =
      (map b (homAct Y Z)).comp (homAct Y Z) := by
  let i := Hom.id (T b (homBase Y Z))
  let j := Hom.id (T b (T b (homBase Y Z)))
  apply applyHom_injective Y Z
  change applyHom Y Z ((kc j i).comp (homAct Y Z)) =
    applyHom Y Z (j.comp ((map b (homAct Y Z)).comp (homAct Y Z)))
  rw [apply_action, rctx_kc, pull_comp, apply_effect, ← apply_action]
  rfl

theorem linear_apply_iff (f : Hom X.A (homBase Y Z)) :
    LinearLeft X Y.A Z (applyHom Y Z f) ↔
      (map b f).comp (homAct Y Z) = (act X).comp f := by
  have h := apply_effect (Hom.id (T b X.A)) f
  change applyHom Y Z ((map b f).comp (homAct Y Z)) = pull Z (costrength b X.A Y.A) _ at h
  rw [LinearLeft, ← h, ← applyHom_comp, (applyHom_injective Y Z).eq_iff, eq_comm]

end Silmaril.SSA.HeapLocal.Algebra.Proofs
