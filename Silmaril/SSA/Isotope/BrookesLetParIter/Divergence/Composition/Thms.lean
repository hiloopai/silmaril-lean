module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Composition.Defs
public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Thms
public import Silmaril.Semantics.Brookes.Divergence.Composition.Thms
import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Composition.Interpretation

public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence

open Silmaril.Isotope.LetIter.ProofRelevant.Semantics
open Silmaril.Semantics.Brookes.Divergence

/-- The multi-step machine projects to the existing typed feedback operation. -/
theorem completed_evalIterMachines {A B : SCType} {X : Type} {Y : value A → Type}
    (seed : Machine Store X (value A))
    (body : (a : value A) → Machine Store (Y a) (value (coprod B A)))
    (entry : (a : value A) → Y a) (start : X) :
    (evalIterMachines (A := A) (B := B) seed body entry).completed (.inl start) =
      Parallel.evalIter (A := A) (B := B) (seed.completed start)
        (fun a => (body a).completed (entry a)) :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Composition.completed_evalIterMachines
    (A := A) (B := B) seed body entry start

/-- Agreement for the typed `.iter` at the given environment, assuming the
component machines project to the corresponding typed seed and body. -/
theorem completed_denote_iterMachines {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n : Nat}
    {β : BoundCtx SCType n} {a : LetParIter.Tm ν Instr n} {b : LetParIter.Tm ν Instr (n + 1)}
    {A B : SCType} (ha : Parallel.Derivation Instr Γ β a A)
    (hb : Parallel.Derivation Instr Γ (.snoc β A) b (coprod B A))
    (γ : CtxDen Γ) (ρ : BoundDen β) {X : Type} {Y : value A → Type}
    (seed : Machine Store X (value A)) (start : X)
    (body : (a : value A) → Machine Store (Y a) (value (coprod B A)))
    (entry : (a : value A) → Y a)
    (hseed : seed.completed start = LetParIter.denote (ε := Bool) pairing ha γ ρ)
    (hbody : ∀ x, (body x).completed (entry x) = LetParIter.denote (ε := Bool) pairing hb γ (ρ, x)) :
    (evalIterMachines (A := A) (B := B) seed body entry).completed (.inl start) =
      LetParIter.denote (ε := Bool) pairing (.iter (h := rfl) ha hb) γ ρ := by
  rw [completed_evalIterMachines (A := A) (B := B)]
  exact congrArg₂ (Parallel.evalIter (A := A) (B := B)) hseed (funext hbody)

end Silmaril.Isotope.BrookesLetParIter.Divergence
