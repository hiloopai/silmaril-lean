module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Native.Comparison.Plan.Defs
public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.IterationLaw.Simulation.Thms
import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Native.Renaming.Thms

/-! The extra binder keeps the first seed value while feedback updates the
body's current argument. Native renaming removes that saved binder from the
entire lowered body family. -/

public section

namespace Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.NativeFeedback

open Silmaril.Isotope
open Silmaril.Isotope.BrookesLetParIter
open Silmaril.Isotope.BrookesLetParIter.Divergence
open Silmaril.Isotope.BrookesLetParIter.Divergence.IterationLaw (loop loop_bindLoop_comparison)
open Silmaril.Isotope.BrookesLetParIter.Divergence.Native (lowerNative_underBinder)
open Silmaril.Isotope.LetIter.ProofRelevant.LocallyNameless (HasType)
open Silmaril.Isotope.LetIter.ProofRelevant.LocallyNameless.TypedEquiv (Deriv)
open Silmaril.Isotope.LetIter.ProofRelevant.Semantics

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n : Nat} {β : BoundCtx SCType n}
  {A B : SCType} {a : LetIter.LocallyNameless.Tm ν Instr n}
  {b : LetIter.LocallyNameless.Tm ν Instr (n + 1)}

private theorem lowerNative_bound (ha : HasType Instr Γ β a A)
    (hb : HasType Instr Γ (.snoc β A) b (coprod B A)) (γ : CtxDen Γ) (ρ : BoundDen β) :
    lowerNative (.let₁ ha (.iter HasType.newest hb.underBinder)) γ ρ =
      (lowerNative ha γ ρ).bind (fun saved =>
        loop (.returning saved) (fun current => lowerNative hb γ (ρ, current))) := by
  let seed := lowerNative ha γ ρ
  let body (current : value A) : Lowered (value B ⊕ value A) := lowerNative hb γ (ρ, current)
  let shifted (saved current : value A) : Lowered (value B ⊕ value A) :=
    lowerNative (hb.underBinder (X := A)) γ ((ρ, saved), current)
  change seed.bind (fun saved => loop (.returning saved) (shifted saved)) =
    seed.bind (fun saved => loop (.returning saved) body)
  apply congrArg seed.bind
  funext saved
  apply congrArg (loop (.returning saved))
  funext current
  exact lowerNative_underBinder (X := A) hb γ ρ saved current

private theorem entry_comparison (ha : HasType Instr Γ β a A)
    (hb : HasType Instr Γ (.snoc β A) b (coprod B A)) (γ : CtxDen Γ) (ρ : BoundDen β) :
    Silmaril.Isotope.BrookesLetParIter.Divergence.IterationLaw.Compares
      (lowerNative (.iter ha hb) γ ρ)
      (lowerNative (.let₁ ha (.iter HasType.newest hb.underBinder)) γ ρ) := by
  rw [lowerNative_bound ha hb γ ρ]
  exact loop_bindLoop_comparison (lowerNative ha γ ρ) (fun current => lowerNative hb γ (ρ, current))

theorem iterBind (ha : HasType Instr Γ β a A)
    (hb : HasType Instr Γ (.snoc β A) b (coprod B A)) :
    Native.Compares (Deriv.iterBind ha hb) :=
  fun γ ρ => (entry_comparison ha hb γ ρ).mutuallySimulates

theorem iterBind_parallelEquivalent (ha : HasType Instr Γ β a A)
    (hb : HasType Instr Γ (.snoc β A) b (coprod B A)) (γ : CtxDen Γ) (ρ : BoundDen β) :
    let p := lowerNative (.iter ha hb) γ ρ
    let q := lowerNative (.let₁ ha (.iter HasType.newest hb.underBinder)) γ ρ
    p.machine.ParallelEquivalent p.entry q.machine q.entry :=
  (entry_comparison ha hb γ ρ).parallelEquivalent

end Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.NativeFeedback
