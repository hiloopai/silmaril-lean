module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Lowering.Defs
public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Composition.Thms

public section

namespace Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Lowering

open Silmaril.Isotope
open Silmaril.Isotope.BrookesLetParIter
open Silmaril.Isotope.BrookesLetParIter.Divergence
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics
open Silmaril.Semantics.Brookes
open Silmaril.Semantics.Brookes.Divergence

private theorem completed_bind {A B : Type} (p : Lowered A) (next : A → Lowered B) :
    (p.bind next).completed = p.completed.bind (fun a => (next a).completed) := by
  unfold Lowered.completed Lowered.bind
  rw [Machine.completed_bind]
  simp only [Machine.completed_indexed]

theorem completed_lower {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n : Nat}
    {β : BoundCtx SCType n} {t : LetParIter.Tm ν Instr n} {A : SCType}
    (d : Parallel.Derivation Instr Γ β t A) (γ : CtxDen Γ) (ρ : BoundDen β) :
    (lower d γ ρ).completed = LetParIter.denote (ε := Bool) pairing d γ ρ := by
  induction d with
  | fv h => exact Machine.completed_returning (CtxDen.lookup γ _ h)
  | bv => exact Machine.completed_returning (BoundDen.get ρ _)
  | unit => exact Machine.completed_returning ()
  | op ha ih =>
    simp only [lower, LetParIter.denote, completed_bind, ih]
    congr 1
    funext a
    exact (Machine.completed_once (instruction _ a)).trans (instruction_completed _ a)
  | let₁ ha hb iha ihb =>
    simp only [lower, LetParIter.denote, completed_bind, iha]
    congr 1
    funext a
    exact ihb (ρ, a)
  | pair ha hb iha ihb =>
    simp only [lower, LetParIter.denote, completed_bind, iha, ihb]
    congr 1
    funext a
    congr 1
    funext b
    exact Machine.completed_returning (a, b)
  | let₂ ha hb iha ihb =>
    simp only [lower, LetParIter.denote, completed_bind, iha]
    congr 1
    funext ab
    exact ihb ((ρ, ab.1), ab.2)
  | inl ha ih =>
    simp only [lower, LetParIter.denote, completed_bind, ih]
    congr 1
    funext a
    exact Machine.completed_returning (Sum.inl a)
  | inr hb ih =>
    simp only [lower, LetParIter.denote, completed_bind, ih]
    congr 1
    funext b
    exact Machine.completed_returning (Sum.inr b)
  | case he hl hr ihe ihl ihr =>
    simp only [lower, LetParIter.denote, completed_bind, ihe]
    congr 1
    funext e
    cases e with
    | inl a => exact ihl (ρ, a)
    | inr b => exact ihr (ρ, b)
  | abort ha ih =>
    simp only [lower, LetParIter.denote, completed_bind, ih]
    congr 1
    funext e
    exact Empty.elim e
  | iter ha hb iha ihb =>
    exact completed_denote_iterMachines ha hb γ ρ
      (lower ha γ ρ).machine (lower ha γ ρ).entry
      (fun a => (lower hb γ (ρ, a)).machine) (fun a => (lower hb γ (ρ, a)).entry)
      (iha ρ) (fun a => ihb (ρ, a))
  | par ha hb iha ihb =>
    exact completed_denote_par ha hb γ ρ
      (lower ha γ ρ).machine (lower hb γ ρ).machine (lower ha γ ρ).entry (lower hb γ ρ).entry
      (iha ρ) (ihb ρ)

end Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Lowering
