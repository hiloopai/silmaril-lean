module

import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.Uniformity.Thms
meta import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.Uniformity.Axioms

open Silmaril
open Silmaril.Isotope
open Silmaril.Isotope.BrookesLetParIter
open Silmaril.Isotope.BrookesLetParIter.Divergence
open Silmaril.Isotope.BrookesLetParIter.Divergence.IterationLaw.Uniformity
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics
open Silmaril.Semantics.Brookes.Divergence

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n : Nat}
  {β : BoundCtx SCType n} {a : LetParIter.Tm ν Instr n} {h b b' : LetParIter.Tm ν Instr (n + 1)}
  {A A' B : SCType}
  (da : Parallel.Derivation Instr Γ β a A)
  (dh : Parallel.Derivation Instr Γ (.snoc β A) h A')
  (db : Parallel.Derivation Instr Γ (.snoc β A) b (coprod B A))
  (db' : Parallel.Derivation Instr Γ (.snoc β A') b' (coprod B A'))

example (hp : Parallel.Pure (⊥ : Bool) h)
    (square : LetParIter.Equiv (⊥ : Bool) Γ
      (LetParIter.Typing.uniformityLeft db dh) (LetParIter.Typing.uniformityRight db' dh)) :
    LetParIter.Equiv (⊥ : Bool) Γ (.iter (h := rfl) da db) (.iter (h := rfl) (.let₁ da dh) db') :=
  .iterUniformity da dh hp db db' square

example (γ : CtxDen Γ) (ρ : BoundDen β) (f : value A → value A')
    (square : Square dh db db' γ ρ) (normalize : Normalization da dh db db' γ ρ f)
    {C : Type} (ctx : ParallelContext Store (value B) C) :
    let p := lower (.iter (h := rfl) da db) γ ρ
    let q := lower (.iter (h := rfl) (.let₁ da dh) db') γ ρ
    (ctx.plug q.machine).ObservationsLE (ctx.start q.entry) (ctx.plug p.machine) (ctx.start p.entry) :=
  (iterUniformity_parallelEquivalent_of da dh db db' γ ρ f square normalize).2 ctx

example (γ : CtxDen Γ) (ρ : BoundDen β) (f : value A → value A')
    (square : Square dh db db' γ ρ) (pureMap : PureMap dh γ ρ f)
    (weaken : ∀ prior current : value A,
      lower (LetParIter.Typing.underBinder (X := A) dh) γ ((ρ, prior), current) =
        lower dh γ (ρ, current))
    (subst : Substitution dh db' γ ρ f) :
    Nonempty (Bilateral (lower (.iter (h := rfl) da db) γ ρ)
      (lower (.iter (h := rfl) (.let₁ da dh) db') γ ρ)) := by
  obtain ⟨normalize⟩ := normalization_of_pureMap da dh db db' γ ρ f pureMap weaken subst
  exact iterUniformity_simulation_of da dh db db' γ ρ f square normalize

run_cmd Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.Uniformity.auditAxioms
