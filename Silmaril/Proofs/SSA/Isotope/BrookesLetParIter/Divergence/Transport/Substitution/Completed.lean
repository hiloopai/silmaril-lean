module

public import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.Machine
public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Lowering.Thms

public section

namespace Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution

open Silmaril.Isotope
open Silmaril.Isotope.BrookesLetParIter
open Silmaril.Isotope.BrookesLetParIter.Divergence
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics
open Silmaril.Isotope.LetParIter
open Silmaril.Semantics.Brookes
open Silmaril.Semantics.Brookes.Divergence

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n k : Nat}
    {β : BoundCtx SCType n} {δ : BoundCtx SCType k} {A B : SCType}

theorem completed_lower_bsubst {t : LetParIter.Tm ν Instr n} {σ : Fin n → LetParIter.Tm ν Instr k}
    (d : Parallel.Derivation Instr Γ β t A) (s : Subst (Γ := Γ) β δ σ)
    (γ : CtxDen Γ) (ρ : BoundDen δ) (ξ : BoundDen β)
    (hs : ∀ i, ∃ steps, (lower (s i) γ ρ).SilentReturn (BoundDen.get ξ i) steps) :
    (lower (Typing.bsubst s d) γ ρ).completed = (lower d γ ξ).completed := by
  rw [completed_lower, completed_lower]
  apply LetParIter.denote_bsubst pairing d s γ ρ ξ
  intro i
  obtain ⟨_, hi⟩ := hs i
  exact (completed_lower (s i) γ ρ).symm.trans (completed hi)

set_option backward.isDefEq.respectTransparency false in
private theorem completed_instantiate {t : LetParIter.Tm ν Instr n}
    {u : LetParIter.Tm ν Instr (n + 1)}
    (da : Parallel.Derivation Instr Γ β t A)
    (db : Parallel.Derivation Instr Γ (.snoc β A) u B)
    (γ : CtxDen Γ) (ρ : BoundDen β) {a : value A} {steps : Nat}
    (ha : (lower da γ ρ).SilentReturn a steps) :
    (lower (Typing.instantiate db da) γ ρ).completed = (lower db γ (ρ, a)).completed := by
  unfold Typing.instantiate
  apply completed_lower_bsubst db _ γ ρ (ρ, a)
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact ⟨_, ha⟩
  · exact ⟨0, returning (BoundDen.get ρ j)⟩

theorem completed_lower_letBeta {t : LetParIter.Tm ν Instr n} {u : LetParIter.Tm ν Instr (n + 1)}
    (da : Parallel.Derivation Instr Γ β t A)
    (db : Parallel.Derivation Instr Γ (.snoc β A) u B)
    (γ : CtxDen Γ) (ρ : BoundDen β) {a : value A} {steps : Nat}
    (ha : (lower da γ ρ).SilentReturn a steps) :
    (lower (.let₁ da db) γ ρ).completed = (lower (Typing.instantiate db da) γ ρ).completed := by
  rw [completed_instantiate da db γ ρ ha]
  unfold lower Lowered.completed Lowered.bind
  rw [Machine.completed_bind, completed ha, Behavior.ret_bind, Machine.completed_indexed]

end Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution
