module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.Defs

public section

namespace Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution

open Silmaril.Isotope
open Silmaril.Isotope.BrookesLetParIter
open Silmaril.Isotope.BrookesLetParIter.Divergence
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics
open Silmaril.Isotope.LetParIter
open Silmaril.Semantics.Brookes.Divergence

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n k : Nat}
  {β : BoundCtx SCType n} {δ : BoundCtx SCType k}
  {σ : Fin n → LetParIter.Tm ν Instr k} {γ : CtxDen Γ} {ρ : BoundDen δ} {ξ : BoundDen β}

set_option backward.isDefEq.respectTransparency false in
private theorem returning_up {s : Subst (Γ := Γ) β δ σ}
    (hs : ∀ i, lower (s i) γ ρ = Lowered.returning (BoundDen.get ξ i))
    (A : SCType) (a : value A) :
    ∀ i, lower (s.up A i) γ (ρ, a) = Lowered.returning (BoundDen.get (β := .snoc β A) (ξ, a) i) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · exact (lower_lift (X := A) (s j) γ ρ a).trans (hs j)

set_option backward.isDefEq.respectTransparency false in
theorem lower_bsubst_returning {t : LetParIter.Tm ν Instr n} {A : SCType}
    (d : Parallel.Derivation Instr Γ β t A) (s : Subst (Γ := Γ) β δ σ)
    (γ : CtxDen Γ) (ρ : BoundDen δ) (ξ : BoundDen β)
    (hs : ∀ i, lower (s i) γ ρ = Lowered.returning (BoundDen.get ξ i)) :
    lower (Typing.bsubst s d) γ ρ = lower d γ ξ := by
  induction d generalizing k δ with
  | fv | unit => simp only [Typing.bsubst, lower]
  | bv => simpa only [Typing.bsubst, lower] using hs _
  | op _ ih | inl _ ih | inr _ ih | abort _ ih =>
      simp only [Typing.bsubst, lower, ih s ρ ξ hs]
  | pair _ _ iha ihb =>
      simp only [Typing.bsubst, lower, iha s ρ ξ hs, ihb s ρ ξ hs]
  | let₁ _ _ iha ihb =>
      simp only [Typing.bsubst, lower, iha s ρ ξ hs]
      apply congrArg (Lowered.bind _)
      funext a
      exact ihb (s.up _) (ρ, a) (ξ, a) (returning_up hs _ a)
  | let₂ _ _ iha ihb =>
      simp only [Typing.bsubst, lower, iha s ρ ξ hs]
      apply congrArg (Lowered.bind _)
      funext ab
      exact ihb ((s.up _).up _) _ _ (returning_up (returning_up hs _ ab.1) _ ab.2)
  | case _ _ _ ihe ihl ihr =>
      simp only [Typing.bsubst, lower, ihe s ρ ξ hs]
      apply congrArg (Lowered.bind _)
      funext e
      cases e with
      | inl a => exact ihl (s.up _) (ρ, a) (ξ, a) (returning_up hs _ a)
      | inr a => exact ihr (s.up _) (ρ, a) (ξ, a) (returning_up hs _ a)
  | iter _ _ iha ihb =>
      simp only [Typing.bsubst]
      exact congrArg₂ (fun seed body => (⟨_, .inl seed.entry,
          seed.machine.iterateMachines (fun a => (body a).machine) (fun a => (body a).entry)⟩ : Lowered _))
        (iha s ρ ξ hs) (funext fun a => ihb (s.up _) (ρ, a) (ξ, a) (returning_up hs _ a))
  | par _ _ iha ihb =>
      simp only [Typing.bsubst]
      exact congrArg₂ (fun left right =>
        (⟨_, (left.entry, right.entry), left.machine.parallel right.machine⟩ : Lowered _))
        (iha s ρ ξ hs) (ihb s ρ ξ hs)

end Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution
