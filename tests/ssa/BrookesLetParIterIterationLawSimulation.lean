module

import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.Simulation.Thms
meta import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.Simulation.Axioms

open Silmaril
open Silmaril.Isotope
open Silmaril.Isotope.BrookesLetParIter
open Silmaril.Isotope.BrookesLetParIter.Divergence
open Silmaril.Isotope.BrookesLetParIter.Divergence.IterationLaw
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics
open Silmaril.Semantics.Brookes.Divergence

example {A B : Type} (seed : Lowered A) (body : A → Lowered (B ⊕ A)) :
    (loop seed body).MutuallySimulates
      (seed.bind fun a => loop (Lowered.returning a) body) :=
  loop_bindLoop_mutuallySimulates seed body

example {A B : Type} (seed : Lowered A) (body : A → Lowered (B ⊕ A)) :
    (loop seed body).MutuallySimulates (unfoldLoop seed body) :=
  loop_unfoldLoop_mutuallySimulates seed body

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n : Nat}
  {β : BoundCtx SCType n} {a : LetParIter.Tm ν Instr n} {b : LetParIter.Tm ν Instr (n + 1)}
  {A B : SCType}
  (da : Parallel.Derivation Instr Γ β a A)
  (db : Parallel.Derivation Instr Γ (.snoc β A) b (coprod B A))
  (γ : CtxDen Γ) (ρ : BoundDen β)

example : (lower (folded da db) γ ρ).MutuallySimulates (lower (bound da db) γ ρ) :=
  (iterBind_comparison da db γ ρ).mutuallySimulates

example : (lower (folded da db) γ ρ).MutuallySimulates (lower (unfolded da db) γ ρ) :=
  (iterFixpoint_comparison da db γ ρ).mutuallySimulates

run_cmd Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.Simulation.auditAxioms
