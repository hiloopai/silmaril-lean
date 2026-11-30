module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.Uniformity.Defs
public import Silmaril.Semantics.Brookes.Divergence.Simulation.Uniformity.Bilateral
import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.Uniformity.Transfer
import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.Uniformity.Normalization

public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence.IterationLaw.Uniformity

open LetIter.ProofRelevant.Semantics
open Silmaril.Semantics.Brookes.Divergence

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n : Nat}
  {β : BoundCtx SCType n} {a : LetParIter.Tm ν Instr n} {h b b' : LetParIter.Tm ν Instr (n + 1)}
  {A A' B : SCType}

/-- A per-value comparison with a pure return supplies the seed and continue
cleanup. The right side uses the separate typed substitution comparison. -/
theorem normalization_of_pureMap
    (da : Parallel.Derivation Instr Γ β a A)
    (dh : Parallel.Derivation Instr Γ (.snoc β A) h A')
    (db : Parallel.Derivation Instr Γ (.snoc β A) b (coprod B A))
    (db' : Parallel.Derivation Instr Γ (.snoc β A') b' (coprod B A'))
    (γ : CtxDen Γ) (ρ : BoundDen β) (f : value A → value A')
    (pureMap : PureMap dh γ ρ f)
    (weaken : ∀ prior current : value A,
      lower (LetParIter.Typing.underBinder (X := A) dh) γ ((ρ, prior), current) =
        lower dh γ (ρ, current))
    (subst : Substitution dh db' γ ρ f) :
    Nonempty (Normalization da dh db db' γ ρ f) :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.Uniformity.normalization_nonempty
    da dh db db' γ ρ f pureMap weaken subst

/-- Lift the ranked induction hypothesis on the exact typed square to the
seeded endpoints of `LetParIter.Equiv.iterUniformity`. -/
theorem iterUniformity_simulation_of
    (da : Parallel.Derivation Instr Γ β a A)
    (dh : Parallel.Derivation Instr Γ (.snoc β A) h A')
    (db : Parallel.Derivation Instr Γ (.snoc β A) b (coprod B A))
    (db' : Parallel.Derivation Instr Γ (.snoc β A') b' (coprod B A'))
    (γ : CtxDen Γ) (ρ : BoundDen β) (f : value A → value A')
    (square : Square dh db db' γ ρ) (normalize : Normalization da dh db db' γ ρ f) :
    Nonempty (Bilateral (lower (.iter (h := rfl) da db) γ ρ)
      (lower (.iter (h := rfl) (.let₁ da dh) db') γ ρ)) :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.Uniformity.transfer
    da dh db db' γ ρ f square normalize

/-- The same ranked square validates the exact typed generators under
arbitrary parallel peers. -/
theorem iterUniformity_parallelEquivalent_of
    (da : Parallel.Derivation Instr Γ β a A)
    (dh : Parallel.Derivation Instr Γ (.snoc β A) h A')
    (db : Parallel.Derivation Instr Γ (.snoc β A) b (coprod B A))
    (db' : Parallel.Derivation Instr Γ (.snoc β A') b' (coprod B A'))
    (γ : CtxDen Γ) (ρ : BoundDen β) (f : value A → value A')
    (square : Square dh db db' γ ρ) (normalize : Normalization da dh db db' γ ρ f) :
    let p := lower (.iter (h := rfl) da db) γ ρ
    let q := lower (.iter (h := rfl) (.let₁ da dh) db') γ ρ
    p.machine.ParallelEquivalent p.entry q.machine q.entry := by
  obtain ⟨sim⟩ := iterUniformity_simulation_of da dh db db' γ ρ f square normalize
  exact sim.parallelEquivalent

end Silmaril.Isotope.BrookesLetParIter.Divergence.IterationLaw.Uniformity
