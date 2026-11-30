module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.Uniformity.Defs
import Silmaril.Semantics.Brookes.Divergence.Simulation.Uniformity.Bilateral

public section

namespace Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.Uniformity

open Silmaril.Isotope
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics
open Silmaril.Isotope.BrookesLetParIter
open Silmaril.Isotope.BrookesLetParIter.Divergence
open Silmaril.Isotope.BrookesLetParIter.Divergence.IterationLaw.Uniformity
open Silmaril.Semantics.Brookes.Divergence

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n : Nat}
  {β : BoundCtx SCType n} {a : LetParIter.Tm ν Instr n} {h b b' : LetParIter.Tm ν Instr (n + 1)}
  {A A' B : SCType}

theorem transfer
    (da : Parallel.Derivation Instr Γ β a A)
    (dh : Parallel.Derivation Instr Γ (.snoc β A) h A')
    (db : Parallel.Derivation Instr Γ (.snoc β A) b (coprod B A))
    (db' : Parallel.Derivation Instr Γ (.snoc β A') b' (coprod B A'))
    (γ : CtxDen Γ) (ρ : BoundDen β) (f : value A → value A')
    (square : Square dh db db' γ ρ) (normalize : Normalization da dh db db' γ ρ f) :
    Nonempty (Bilateral (lower (.iter (h := rfl) da db) γ ρ)
      (lower (.iter (h := rfl) (.let₁ da dh) db') γ ρ)) := by
  let body x := lower db γ (ρ, x)
  let body' x := lower db' γ (ρ, x)
  have ready (x : value A) :
      Bilateral (mapReturn (body x) (Sum.map id f)) (body' (f x)) :=
    ((normalize.left x).trans (Classical.choice (square x))).trans (normalize.right x)
  exact ⟨Machine.Bilateral.iterateMap
    (body := fun x => (body x).machine) (body' := fun x => (body' x).machine)
    (enter := fun x => (body x).entry) (enter' := fun x => (body' x).entry)
    normalize.seed ready⟩

end Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.Uniformity
