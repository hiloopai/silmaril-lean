module

import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.Thms
meta import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.Axioms

open Silmaril
open Silmaril.Isotope
open Silmaril.Isotope.BrookesLetParIter
open Silmaril.Isotope.BrookesLetParIter.Divergence
open Silmaril.Isotope.BrookesLetParIter.Divergence.IterationLaw
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics
open Silmaril.Semantics.Brookes.Divergence

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n : Nat}
  {β : BoundCtx SCType n} {a : LetParIter.Tm ν Instr n} {b : LetParIter.Tm ν Instr (n + 1)}
  {A B : SCType}
  (da : Parallel.Derivation Instr Γ β a A)
  (db : Parallel.Derivation Instr Γ (.snoc β A) b (coprod B A))

example : LetParIter.Equiv (⊥ : Bool) Γ (folded da db) (bound da db) := .iterBind da db

example : LetParIter.Equiv (⊥ : Bool) Γ (folded da db) (unfolded da db) := .iterFixpoint da db

example (γ : CtxDen Γ) (ρ : BoundDen β)
    {C : Type} (ctx : ParallelContext Store (value B) C) :
    let p := lower (folded da db) γ ρ
    let q := lower (unfolded da db) γ ρ
    Comparison.At (p := ctx.plug p.machine) (q := ctx.plug q.machine)
      (ctx.start p.entry) (ctx.start q.entry) :=
  Comparison.At.plug (iterFixpoint_comparison da db γ ρ) ctx

example (γ : CtxDen Γ) (ρ : BoundDen β)
    {C : Type} (ctx : ParallelContext Store (value B) C) :
    let p := lower (folded da db) γ ρ
    let q := lower (bound da db) γ ρ
    (ctx.plug q.machine).ObservationsLE (ctx.start q.entry) (ctx.plug p.machine) (ctx.start p.entry) :=
  (iterBind_parallelEquivalent da db γ ρ).2 ctx

run_cmd Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.auditAxioms
