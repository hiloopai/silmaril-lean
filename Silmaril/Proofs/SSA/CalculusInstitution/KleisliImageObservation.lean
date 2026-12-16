module

public import Silmaril.SSA.CalculusInstitution.KleisliImageObservationDefs

/-!
# Coordinatewise evaluation

New inductions adapted from Neel Krishnaswami's heterogeneous congruence
argument in `lean/SSA/Model/Transport.lean`. Coordinate projection need
not be invertible. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace Silmaril.Proofs.SSA.CalculusInstitution.KleisliImage

open Silmaril.SSA.CalculusInstitution.Freyd.KleisliImage
open CategoryTheory MonoidalCategory _root_.SSA

universe u v w
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  {S : Sig} {E : IndexedElgotFreyd.{w} V} (I : Interp S (sequences E)) (n : ℕ)
  {Γ : Ctx S} {A : S.Ty} {ε : Eff}

theorem point_var (x : Var Γ A) : HEq ((point I n).var x) (I.var x) := by
  induction x with
  | z => exact HEqC.snd (point_ctx I n _) rfl
  | s _ ih =>
    exact HEqC.comp (HEqC.tensor_eq (point_ctx I n _) rfl) (point_ctx I n _) rfl
      (HEqC.fst (point_ctx I n _) rfl) ih

local macro "point_congr" : tactic => `(tactic|
  repeat' first
  | assumption
  | exact point_ctx _ _ _
  | exact point_var _ _ _
  | rfl
  | apply HEqC.tensor_eq
  | apply HEqC.sum_eq
  | apply IndexedFreyd.pure_heq
  | apply IndexedFreyd.bind_heq
  | apply IndexedFreyd.reidx_heq
  | apply IndexedFreyd.case_heq
  | apply IndexedFreyd.abort_heq
  | apply IndexedElgotFreyd.iter_heq
  | apply HEqC.comp
  | apply HEqC.lift
  | apply HEqC.id
  | apply HEqC.toUnit
  | apply HEqC.fst
  | apply HEqC.snd
  | apply HEqC.inl
  | apply HEqC.inr
  | apply HEqC.case
  | apply HEqC.abort)

theorem point_eval (t : Tm S ε Γ A) :
    HEq ((point I n).interp t) ((I.interp t).val n) := by
  induction t <;> simp only [Interp.interp] <;> point_congr

private theorem point_evalP_aux (t : Tm S ε Γ A) :
    ∀ h : ε = Eff.pure, HEq ((point I n).interpP (h ▸ t)) (I.interpP (h ▸ t)) := by
  induction t <;> intro h <;> cases h <;> simp only [Interp.interpP] <;> point_congr <;> aesop

theorem point_evalP (t : Tm S .pure Γ A) :
    HEq ((point I n).interpP t) (I.interpP t) := point_evalP_aux I n t rfl

end Silmaril.Proofs.SSA.CalculusInstitution.KleisliImage
