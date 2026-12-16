module

public import Silmaril.Calculi.SSABridge.Relational.Defs
public import Silmaril.Calculi.SSABridge.Regions.Thms
public import Silmaril.Calculi.SSABridge.Values.Thms
public import Silmaril.SSA.Krishnaswami.Iter.Sound.Thms
import Silmaril.Proofs.Calculi.SSABridge.Relational

/-! # Relational adequacy for Neel Krishnaswami's λ_iter

The observations below are finite returns. Quantification is over *all*
runtime outputs, including ones that do not encode a value of the result type.
-/

public section

namespace Silmaril.Calculi.SSABridge.Relational

open Isotope (Value)
open Isotope.LetIter.Semantics (Eval)
open Isotope.Morphism.SSAIter (envOfBound)

universe u
variable {S : SSA.Sig} (I : SSA.Interp S SSA.TypeModel.rel.{u})
  {Γ : SSA.Ctx S} {A : S.Ty} {ε : SSA.Eff}

theorem pack_injective (A : S.Ty) : Function.Injective (pack I A) :=
  Proofs.pack_injective I A

theorem environment_index (x : SSA.Var Γ A) (d : I.ctx Γ) :
    environment I Γ d (index x) = pack I A (I.var x d) :=
  Proofs.environment_index I x d

/-- Native evaluation and membership in the source relation determine one another. -/
theorem eval_iff (a : SSA.Tm S ε Γ A) (d : I.ctx Γ) (v : Value (Atom I)) :
    Eval (step I) Empty.elim (environment I Γ d) (toIter a) () v () ↔
      ∃ y, y ∈ I.interp a d ∧ pack I A y = v :=
  Proofs.eval_iff I a d v

theorem region_iff (a : SSA.Tm S ε Γ A) (d : I.ctx Γ) (v : Value (Atom I)) (l : Nat) :
    Isotope.LambdaSSA.Semantics.Region.Eval (step I) (envOfBound (environment I Γ d))
      (toRegion a) () l v () ↔ l = 0 ∧ ∃ y, y ∈ I.interp a d ∧ pack I A y = v :=
  Proofs.region_iff I a d v l

theorem packed_region_iff (a : SSA.Tm S ε Γ A) (d : I.ctx Γ) (y : I.ty A) :
    Isotope.LambdaSSA.Semantics.Region.Eval (step I) (envOfBound (environment I Γ d))
      (toRegion a) () 0 (pack I A y) () ↔ y ∈ I.interp a d :=
  Proofs.packed_region_iff I a d y

theorem interp_eq_iff (a b : SSA.Tm S ε Γ A) :
    I.interp a = I.interp b ↔ ∀ d l v,
      Isotope.LambdaSSA.Semantics.Region.Eval (step I) (envOfBound (environment I Γ d))
        (toRegion a) () l v () ↔
      Isotope.LambdaSSA.Semantics.Region.Eval (step I) (envOfBound (environment I Γ d))
        (toRegion b) () l v () :=
  Proofs.interp_eq_iff I a b

/-- Source equations preserve and reflect finite returns under the model's instructions. -/
theorem eqv_region_iff {a b : SSA.Tm S .imp Γ A} (h : SSA.Eqv a b) (d : I.ctx Γ)
    (l : Nat) (v : Value (Atom I)) :
    Isotope.LambdaSSA.Semantics.Region.Eval (step I) (envOfBound (environment I Γ d))
        (toRegion a) () l v () ↔
      Isotope.LambdaSSA.Semantics.Region.Eval (step I) (envOfBound (environment I Γ d))
        (toRegion b) () l v () :=
  (interp_eq_iff I a b).1 (I.sound h) d l v

/-- The direct expression always returns the unique interpreted pure value. -/
theorem expr_iff (a : SSA.Tm S .pure Γ A) (d : I.ctx Γ) (v : Value (Atom I)) :
    Isotope.LambdaSSA.Semantics.Tm.Eval (step I) (envOfBound (environment I Γ d))
      (toExpr a) () v () ↔ pack I A (I.interpP a d) = v := by
  rw [toExpr_eval_iff a (Isotope.Morphism.SSAIter.envOfBound_agrees _), eval_iff, I.interp_pure]
  change (∃ y, y = I.interpP a d ∧ pack I A y = v) ↔ _
  simp only [exists_eq_left]

/-- Compilation after substitution agrees with reindexing the typed input.
The substituted program may use effects and iteration. -/
theorem subst_region_iff {Δ : SSA.Ctx S} (a : SSA.Tm S ε Γ A) (σ : SSA.Subst Γ Δ)
    (d : I.ctx Δ) (l : Nat) (v : Value (Atom I)) :
    Isotope.LambdaSSA.Semantics.Region.Eval (step I) (envOfBound (environment I Δ d))
        (toRegion (a.subst σ)) () l v () ↔
      Isotope.LambdaSSA.Semantics.Region.Eval (step I) (envOfBound (environment I Γ (I.subst σ d)))
        (toRegion a) () l v () := by
  rw [region_iff, region_iff, I.interp_subst]
  rfl

end Silmaril.Calculi.SSABridge.Relational
