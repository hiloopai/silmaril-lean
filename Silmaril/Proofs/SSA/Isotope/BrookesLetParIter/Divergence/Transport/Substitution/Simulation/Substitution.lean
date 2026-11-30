module

public import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.Simulation.Silent
public import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.Simulation.Dispatch
public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.Thms
public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Contextual.Thms

public section

namespace Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.Simulation

open Silmaril.Isotope
open Silmaril.Isotope.BrookesLetParIter
open Silmaril.Isotope.BrookesLetParIter.Divergence
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics
open Silmaril.Isotope.LetParIter

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n k : Nat}
  {β : BoundCtx SCType n} {δ : BoundCtx SCType k}
  {σ : Fin n → LetParIter.Tm ν Instr k} {A B : SCType}

set_option backward.isDefEq.respectTransparency false in
private theorem simulations_up {s : Subst (Γ := Γ) β δ σ} {γ : CtxDen Γ}
    {ρ : BoundDen δ} {ξ : BoundDen β}
    (hs : ∀ i, (lower (s i) γ ρ).MutuallySimulates (Lowered.returning (BoundDen.get ξ i)))
    (C : SCType) (c : value C) :
    ∀ i, (lower (s.up C i) γ (ρ, c)).MutuallySimulates
      (Lowered.returning (BoundDen.get (β := .snoc β C) (ξ, c) i)) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact Lowered.MutuallySimulates.refl (Lowered.returning c)
  · exact (lower_lift (X := C) (s j) γ ρ c).symm ▸ hs j

set_option backward.isDefEq.respectTransparency false in
theorem lower_bsubst_mutuallySimulates_of {t : LetParIter.Tm ν Instr n}
    (d : Parallel.Derivation Instr Γ β t A) (s : Subst (Γ := Γ) β δ σ)
    (γ : CtxDen Γ) (ρ : BoundDen δ) (ξ : BoundDen β)
    (hs : ∀ i, (lower (s i) γ ρ).MutuallySimulates (Lowered.returning (BoundDen.get ξ i))) :
    (lower (Typing.bsubst s d) γ ρ).MutuallySimulates (lower d γ ξ) := by
  induction d generalizing k δ with
  | fv h => exact Lowered.MutuallySimulates.refl (Lowered.returning (CtxDen.lookup γ _ h))
  | bv => exact hs _
  | unit => exact Lowered.MutuallySimulates.refl (Lowered.returning ())
  | op _ ih | inl _ ih | inr _ ih | abort _ ih =>
      simp only [Typing.bsubst, lower]
      exact (ih s ρ ξ hs).bind (fun _ => Lowered.MutuallySimulates.refl _)
  | let₁ _ _ iha ihb =>
      simp only [Typing.bsubst, lower]
      exact (iha s ρ ξ hs).bind fun a => ihb (s.up _) (ρ, a) (ξ, a) (simulations_up hs _ a)
  | pair _ _ iha ihb =>
      simp only [Typing.bsubst, lower]
      exact (iha s ρ ξ hs).bind fun a =>
        (ihb s ρ ξ hs).bind fun b => Lowered.MutuallySimulates.refl (Lowered.returning (a, b))
  | let₂ _ _ iha ihb =>
      simp only [Typing.bsubst, lower]
      exact (iha s ρ ξ hs).bind fun ab =>
        ihb ((s.up _).up _) _ _ (simulations_up (simulations_up hs _ ab.1) _ ab.2)
  | case _ _ _ ihe ihl ihr =>
      simp only [Typing.bsubst, lower]
      refine (ihe s ρ ξ hs).bind ?_
      intro e
      cases e with
      | inl a => exact ihl (s.up _) (ρ, a) (ξ, a) (simulations_up hs _ a)
      | inr b => exact ihr (s.up _) (ρ, b) (ξ, b) (simulations_up hs _ b)
  | iter _ _ iha ihb =>
      simp only [Typing.bsubst]
      exact (iha s ρ ξ hs).iterateMachines fun a => ihb (s.up _) (ρ, a) (ξ, a) (simulations_up hs _ a)
  | par _ _ iha ihb =>
      simp only [Typing.bsubst]
      exact (iha s ρ ξ hs).parallel (ihb s ρ ξ hs)

theorem lower_bsubst_mutuallySimulates {t : LetParIter.Tm ν Instr n}
    (d : Parallel.Derivation Instr Γ β t A) (s : Subst (Γ := Γ) β δ σ)
    (γ : CtxDen Γ) (ρ : BoundDen δ) (ξ : BoundDen β)
    (hs : ∀ i, ∃ steps, (lower (s i) γ ρ).SilentReturn (BoundDen.get ξ i) steps) :
    (lower (Typing.bsubst s d) γ ρ).MutuallySimulates (lower d γ ξ) := by
  apply lower_bsubst_mutuallySimulates_of d s γ ρ ξ
  intro i
  obtain ⟨_, h⟩ := hs i
  exact silentReturn_mutuallySimulates h

theorem lower_bsubst_pure {t : LetParIter.Tm ν Instr n}
    (d : Parallel.Derivation Instr Γ β t A) (s : Subst (Γ := Γ) β δ σ)
    (hp : ∀ i, Parallel.Pure (⊥ : Bool) (σ i)) (γ : CtxDen Γ) (ρ : BoundDen δ) :
    ∃ ξ : BoundDen β, (∀ i, ∃ steps, (lower (s i) γ ρ).SilentReturn (BoundDen.get ξ i) steps) ∧
      (lower (Typing.bsubst s d) γ ρ).MutuallySimulates (lower d γ ξ) := by
  choose result steps cert using fun i => lower_pure (s i) (hp i) γ ρ
  let ξ := envOf β result
  have hc (i : Fin n) : ∃ steps, (lower (s i) γ ρ).SilentReturn (BoundDen.get ξ i) steps :=
    ⟨steps i, (get_envOf β result i).symm ▸ cert i⟩
  exact ⟨ξ, hc, lower_bsubst_mutuallySimulates d s γ ρ ξ hc⟩

set_option backward.isDefEq.respectTransparency false in
private theorem instantiate_mutuallySimulates {t : LetParIter.Tm ν Instr n}
    {u : LetParIter.Tm ν Instr (n + 1)}
    (da : Parallel.Derivation Instr Γ β t A) (db : Parallel.Derivation Instr Γ (.snoc β A) u B)
    (γ : CtxDen Γ) (ρ : BoundDen β) {a : value A} {steps : Nat}
    (ha : (lower da γ ρ).SilentReturn a steps) :
    (lower (Typing.instantiate db da) γ ρ).MutuallySimulates (lower db γ (ρ, a)) := by
  unfold Typing.instantiate
  apply lower_bsubst_mutuallySimulates db _ γ ρ (ρ, a)
  intro i
  refine Fin.cases ?_ (fun _ => ?_) i
  · exact ⟨steps, ha⟩
  · exact ⟨0, .done rfl⟩

theorem lower_letBeta_mutuallySimulates {t : LetParIter.Tm ν Instr n}
    {u : LetParIter.Tm ν Instr (n + 1)}
    (da : Parallel.Derivation Instr Γ β t A) (db : Parallel.Derivation Instr Γ (.snoc β A) u B)
    (γ : CtxDen Γ) (ρ : BoundDen β) {a : value A} {steps : Nat}
    (ha : (lower da γ ρ).SilentReturn a steps) :
    (lower (.let₁ da db) γ ρ).MutuallySimulates (lower (Typing.instantiate db da) γ ρ) := by
  let body (x : value A) := lower db γ (ρ, x)
  have first : ((lower da γ ρ).bind body).MutuallySimulates ((Lowered.returning a).bind body) :=
    (silentReturn_mutuallySimulates ha).bind fun x => Lowered.MutuallySimulates.refl (body x)
  exact (first.trans (returning_bind_mutuallySimulates a body)).trans
    (instantiate_mutuallySimulates da db γ ρ ha).symm

end Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.Simulation
