module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Lowering.Defs
public import Silmaril.SSA.Isotope.LetParIter.Substitution.Thms
import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Renaming

/-! # Exact typed transport of canonical SC lowering -/

public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence

open LetIter.ProofRelevant.Semantics
open LetParIter

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n k : Nat}
  {β : BoundCtx SCType n} {δ : BoundCtx SCType k} {A X Y Z : SCType}

/-- Lowering a renamed derivation gives the same pointed machine as lowering the
original derivation at the pulled-back environment. -/
theorem lower_rename {t : LetParIter.Tm ν Instr n} (d : Parallel.Derivation Instr Γ β t A)
    (r : BoundCtx.Renaming β δ) (γ : CtxDen Γ) (ρ : BoundDen δ) :
    lower (Typing.rename r d) γ ρ = lower d γ (pullBound r ρ) :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Transport.lower_rename d r γ ρ

/-- Inserting a fresh newest slot preserves the entire lowered machine. -/
theorem lower_lift {t : LetParIter.Tm ν Instr n} (d : Parallel.Derivation Instr Γ β t A)
    (γ : CtxDen Γ) (ρ : BoundDen β) (x : value X) :
    lower (Typing.lift (B := X) d) γ (ρ, x) = lower d γ ρ := by
  exact (lower_rename d (BoundCtx.Renaming.succ β X) γ (ρ, x)).trans
    (congrArg (lower d γ) (pullBound_succ ρ X x))

/-- Inserting a fresh slot below the newest binder preserves its typed value. -/
theorem lower_underBinder {t : LetParIter.Tm ν Instr (n + 1)}
    (d : Parallel.Derivation Instr Γ (.snoc β Y) t A)
    (γ : CtxDen Γ) (ρ : BoundDen β) (x : value X) (y : value Y) :
    lower (Typing.underBinder (X := X) d) γ ((ρ, x), y) = lower d γ (ρ, y) := by
  exact (lower_rename d (BoundCtx.Renaming.underBinder β X Y) γ ((ρ, x), y)).trans
    (congrArg (lower d γ) (pullBound_underBinder ρ (X := X) (Y := Y) x y))

/-- Inserting a fresh slot below two binders preserves both typed values. -/
theorem lower_underTwoBinders {t : LetParIter.Tm ν Instr (n + 2)}
    (d : Parallel.Derivation Instr Γ (.snoc (.snoc β Y) Z) t A)
    (γ : CtxDen Γ) (ρ : BoundDen β) (x : value X) (y : value Y) (z : value Z) :
    lower (Typing.underTwoBinders (X := X) d) γ (((ρ, x), y), z) = lower d γ ((ρ, y), z) := by
  exact (lower_rename d (BoundCtx.Renaming.underTwoBinders β X Y Z) γ (((ρ, x), y), z)).trans
    (congrArg (lower d γ) (pullBound_underTwoBinders ρ (X := X) (Y := Y) (Z := Z) x y z))

end Silmaril.Isotope.BrookesLetParIter.Divergence
