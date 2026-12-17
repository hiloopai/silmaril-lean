module

import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.Uniformity.Transport.Thms
meta import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.Uniformity.Transport.Axioms

open Silmaril
open Silmaril.Isotope
open Silmaril.Isotope.BrookesLetParIter
open Silmaril.Isotope.BrookesLetParIter.Divergence
open Silmaril.Isotope.BrookesLetParIter.Divergence.IterationLaw.Uniformity
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n : Nat}
  {β : BoundCtx SCType n} {a : LetParIter.Tm ν Instr n} {h b b' : LetParIter.Tm ν Instr (n + 1)}
  {A A' B : SCType}
  (da : Parallel.Derivation Instr Γ β a A)
  (dh : Parallel.Derivation Instr Γ (.snoc β A) h A')
  (db : Parallel.Derivation Instr Γ (.snoc β A) b (coprod B A))
  (db' : Parallel.Derivation Instr Γ (.snoc β A') b' (coprod B A'))

example (hp : Parallel.Pure (⊥ : Bool) h)
    (square : LoweringCongruent (LetParIter.Typing.uniformityLeft db dh)
      (LetParIter.Typing.uniformityRight db' dh)) (γ : CtxDen Γ) (ρ : BoundDen β) :
    (lower (.iter (h := rfl) da db) γ ρ).MutuallySimulates
      (lower (.iter (h := rfl) (.let₁ da dh) db') γ ρ) :=
  iterUniformity_mutuallySimulates da dh hp db db' square γ ρ

run_cmd Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.Uniformity.Transport.auditAxioms
