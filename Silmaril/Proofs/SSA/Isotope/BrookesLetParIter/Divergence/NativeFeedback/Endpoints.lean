module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.NativeFeedback.Endpoints.Defs
public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.NativeFeedback.Scheduler.Thms
import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Native.Renaming.Thms

public section

namespace Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.NativeFeedback

open Silmaril.Isotope
open Silmaril.Isotope.BrookesLetParIter
open Silmaril.Isotope.BrookesLetParIter.Divergence
open Silmaril.Isotope.BrookesLetParIter.Divergence.NativeFeedback
open Silmaril.Isotope.LetIter.ProofRelevant.LocallyNameless (HasType)
open Silmaril.Isotope.LetIter.ProofRelevant.LocallyNameless.TypedEquiv (Deriv)
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n : Nat} {β : BoundCtx SCType n}
  {A B C : SCType} {a : LetIter.LocallyNameless.Tm ν Instr n}
  {b c : LetIter.LocallyNameless.Tm ν Instr (n + 1)}

private theorem pointed_bind {U V : Type} (p : Lowered U) (f : U → Lowered V) :
    pointed (p.bind f) = (pointed p).bind (fun x => pointed (f x)) :=
  rfl

theorem iterCodiagonal (ha : HasType Instr Γ β a A)
    (hb : HasType Instr Γ (.snoc β A) b (coprod (coprod B A) A))
    (γ : CtxDen Γ) (ρ : BoundDen β) :
    Simulates (Deriv.iterCodiagonal ha hb) γ ρ := by
  let seed := pointed (lowerNative ha γ ρ)
  let body (x : value A) : Pointed Store ((value B ⊕ value A) ⊕ value A) :=
    pointed (lowerNative hb γ (ρ, x))
  let inner := HasType.iter HasType.newest (hb.underBinder (X := A))
  have inner_eq (x : value A) :
      pointed (lowerNative inner γ (ρ, x)) = (Pointed.returning x).iterate body := by
    change (Pointed.returning x).iterate
      (fun y => pointed (lowerNative (hb.underBinder (X := A)) γ ((ρ, x), y))) = _
    apply congrArg (Pointed.iterate (Pointed.returning x))
    funext y
    exact congrArg pointed (Native.lowerNative_underBinder (X := A) hb γ ρ x y)
  let flat := HasType.case hb HasType.newest (HasType.inr (A := B) HasType.newest)
  have flat_eq (x : value A) :
      pointed (lowerNative flat γ (ρ, x)) = (body x).bind codiagonalBranch := by
    simp only [flat, lowerNative]
    erw [pointed_bind]
    apply congrArg (Pointed.bind (body x))
    funext result
    cases result <;> rfl
  change (seed.iterate (fun x => pointed (lowerNative inner γ (ρ, x)))).MutuallySimulates
    (seed.iterate (fun x => pointed (lowerNative flat γ (ρ, x))))
  erw [funext inner_eq, funext flat_eq]
  exact codiagonal_schedulers seed body

theorem iterNaturality (ha : HasType Instr Γ β a A)
    (hb : HasType Instr Γ (.snoc β A) b (coprod B A))
    (hc : HasType Instr Γ (.snoc β B) c C)
    (γ : CtxDen Γ) (ρ : BoundDen β) :
    Simulates (Deriv.iterNaturality ha hb hc) γ ρ := by
  let seed := pointed (lowerNative ha γ ρ)
  let body (x : value A) : Pointed Store (value B ⊕ value A) :=
    pointed (lowerNative hb γ (ρ, x))
  let k (y : value B) := pointed (lowerNative hc γ (ρ, y))
  let inner := HasType.case hb (HasType.inl (B := A) (hc.underBinder (X := A)))
    (HasType.inr (A := C) HasType.newest)
  have inner_eq (x : value A) :
      pointed (lowerNative inner γ (ρ, x)) = (body x).bind (naturalityBranch k) := by
    simp only [inner, lowerNative]
    erw [pointed_bind]
    apply congrArg (Pointed.bind (body x))
    funext result
    cases result with
    | inl y =>
      change (pointed (lowerNative (hc.underBinder (X := A)) γ ((ρ, x), y))).map Sum.inl =
        (k y).map Sum.inl
      exact congrArg (fun p => (pointed p).map Sum.inl)
        (Native.lowerNative_underBinder (X := A) hc γ ρ x y)
    | inr _ => rfl
  change (naturalityAfter seed body k).MutuallySimulates
    (seed.iterate (fun x => pointed (lowerNative inner γ (ρ, x))))
  erw [funext inner_eq]
  exact naturality_schedulers seed body k

end Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.NativeFeedback
