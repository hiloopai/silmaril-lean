module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Native.Defs

public section

namespace Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native

open Silmaril.Isotope
open Silmaril.Isotope.BrookesLetParIter
open Silmaril.Isotope.BrookesLetParIter.Divergence
open Silmaril.Isotope.LetIter.ProofRelevant.LocallyNameless (HasType)
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType}
  {n k : Nat} {β : BoundCtx SCType n} {δ : BoundCtx SCType k}
  {t : LetIter.LocallyNameless.Tm ν Instr n} {A : SCType}

private theorem lower_bv (i : Fin n) (e : β.get i = A) (γ : CtxDen Γ) (ρ : BoundDen β) :
    lowerNative (e ▸ (HasType.bv (Φ := Instr) (Γ := Γ) (β := β) (ι := i))) γ ρ =
      .returning (e ▸ BoundDen.get ρ i) := by
  cases e
  rfl

private theorem values_up (r : BoundCtx.Renaming β δ) (ρ : BoundDen β) (σ : BoundDen δ)
    (h : ∀ i, BoundDen.get ρ i = r.typed i ▸ BoundDen.get σ (r.toFun i))
    (a : value A) (i : Fin (n + 1)) :
    BoundDen.get (β := .snoc β A) (ρ, a) i =
      (r.up A).typed i ▸ BoundDen.get (β := .snoc δ A) (σ, a) ((r.up A).toFun i) :=
  Fin.cases rfl h i

set_option backward.isDefEq.respectTransparency false in
theorem lowerNative_rename (d : HasType Instr Γ β t A) (r : BoundCtx.Renaming β δ)
    (γ : CtxDen Γ) (ρ : BoundDen β) (σ : BoundDen δ)
    (h : ∀ i, BoundDen.get ρ i = r.typed i ▸ BoundDen.get σ (r.toFun i)) :
    lowerNative (d.rename r) γ σ = lowerNative d γ ρ := by
  induction d generalizing k δ with
  | fv => simp only [HasType.rename, lowerNative]
  | bv =>
    simp only [HasType.rename, lowerNative]
    exact (lower_bv _ _ γ σ).trans (congrArg Lowered.returning (h _).symm)
  | op _ ih => simp only [HasType.rename, lowerNative, ih r ρ σ h]
  | unit => simp only [HasType.rename, lowerNative]
  | let₁ _ _ ih jh =>
    simp only [HasType.rename, lowerNative, ih r ρ σ h]
    congr 1
    funext a
    exact jh (r.up _) (ρ, a) (σ, a) (values_up r ρ σ h a)
  | pair _ _ ih jh =>
    simp only [HasType.rename, lowerNative, ih r ρ σ h, jh r ρ σ h]
  | let₂ _ _ ih jh =>
    simp only [HasType.rename, lowerNative, ih r ρ σ h]
    congr 1
    funext ab
    exact jh ((r.up _).up _) ((ρ, ab.1), ab.2) ((σ, ab.1), ab.2)
      (values_up _ _ _ (values_up r ρ σ h ab.1) ab.2)
  | inl _ ih => simp only [HasType.rename, lowerNative, ih r ρ σ h]
  | inr _ ih => simp only [HasType.rename, lowerNative, ih r ρ σ h]
  | case _ _ _ ih lh rh =>
    simp only [HasType.rename, lowerNative, ih r ρ σ h]
    congr 1
    funext e
    cases e with
    | inl a => exact lh (r.up _) (ρ, a) (σ, a) (values_up r ρ σ h a)
    | inr a => exact rh (r.up _) (ρ, a) (σ, a) (values_up r ρ σ h a)
  | abort _ ih => simp only [HasType.rename, lowerNative, ih r ρ σ h]
  | @iter _ _ _ S _ R da db ih jh =>
    exact congrArg₂
      (fun (seed : Lowered (value S)) (body : value S → Lowered (value R ⊕ value S)) =>
        (⟨_, .inl seed.entry, seed.machine.iterateMachines
          (fun a => (body a).machine) (fun a => (body a).entry)⟩ : Lowered (value R)))
      (ih r ρ σ h)
      (funext fun a => jh (r.up _) (ρ, a) (σ, a) (values_up r ρ σ h a))
  | sub _ _ ih => simp only [HasType.rename, lowerNative, ih r ρ σ h]

end Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native
