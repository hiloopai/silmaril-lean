module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Native.Defs
import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.Renaming

/-! # Exact native machine transport under bound renaming -/

public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence.Native

open LetIter.ProofRelevant.LocallyNameless (HasType)
open LetIter.ProofRelevant.Semantics

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n k : Nat}
  {β : BoundCtx SCType n} {δ : BoundCtx SCType k} {A X Y Z : SCType}

/-- Compatible bound environments give equal pointed machines, including
their control types, entries, and all steps. -/
theorem lowerNative_rename {t : LetIter.LocallyNameless.Tm ν Instr n}
    (d : HasType Instr Γ β t A) (r : BoundCtx.Renaming β δ)
    (γ : CtxDen Γ) (ρ : BoundDen β) (σ : BoundDen δ)
    (h : ∀ i, BoundDen.get ρ i = r.typed i ▸ BoundDen.get σ (r.toFun i)) :
    lowerNative (d.rename r) γ σ = lowerNative d γ ρ :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.lowerNative_rename d r γ ρ σ h

@[simp] theorem lowerNative_lift {t : LetIter.LocallyNameless.Tm ν Instr n}
    (d : HasType Instr Γ β t A) (γ : CtxDen Γ) (ρ : BoundDen β) (x : value X) :
    lowerNative (d.lift (B := X)) γ (ρ, x) = lowerNative d γ ρ :=
  lowerNative_rename d (.succ β X) γ ρ (ρ, x) (fun _ => rfl)

@[simp] theorem lowerNative_underBinder {t : LetIter.LocallyNameless.Tm ν Instr (n + 1)}
    (d : HasType Instr Γ (.snoc β Y) t A) (γ : CtxDen Γ) (ρ : BoundDen β)
    (x : value X) (y : value Y) :
    lowerNative (d.underBinder (X := X)) γ ((ρ, x), y) = lowerNative d γ (ρ, y) :=
  lowerNative_rename d (.underBinder β X Y) γ (ρ, y) ((ρ, x), y)
    (Fin.cases rfl (fun _ => rfl))

@[simp] theorem lowerNative_underTwoBinders {t : LetIter.LocallyNameless.Tm ν Instr (n + 2)}
    (d : HasType Instr Γ (.snoc (.snoc β Y) Z) t A) (γ : CtxDen Γ) (ρ : BoundDen β)
    (x : value X) (y : value Y) (z : value Z) :
    lowerNative (d.underTwoBinders (X := X)) γ (((ρ, x), y), z) = lowerNative d γ ((ρ, y), z) :=
  lowerNative_rename d (.underTwoBinders β X Y Z) γ ((ρ, y), z) (((ρ, x), y), z)
    (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))

@[simp] theorem lowerNative_newest (γ : CtxDen Γ) (ρ : BoundDen β) (a : value A) :
    lowerNative (HasType.newest (Φ := Instr) (β := β) (A := A)) γ (ρ, a) = .returning a :=
  rfl

@[simp] theorem lowerNative_previous (γ : CtxDen Γ) (ρ : BoundDen β)
    (a : value A) (x : value X) :
    lowerNative (HasType.previous (Φ := Instr) (β := β) (A := A) (B := X)) γ ((ρ, a), x) =
      .returning a :=
  rfl

end Silmaril.Isotope.BrookesLetParIter.Divergence.Native
