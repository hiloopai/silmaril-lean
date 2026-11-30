module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.NativeFeedback.Endpoints.Defs
import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.NativeFeedback.Scheduler.Thms
import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.NativeFeedback.Endpoints

/-! # Codiagonal and naturality at the exact native SC endpoints -/

public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence.NativeFeedback

open LetIter.ProofRelevant.LocallyNameless (HasType)
open Silmaril.Isotope.LetIter.ProofRelevant.LocallyNameless.TypedEquiv (Deriv)
open LetIter.ProofRelevant.Semantics

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n : Nat} {β : BoundCtx SCType n}
  {A B C : SCType} {a t : LetIter.LocallyNameless.Tm ν Instr n}
  {b c : LetIter.LocallyNameless.Tm ν Instr (n + 1)}

theorem iterCodiagonal (ha : HasType Instr Γ β a A)
    (hb : HasType Instr Γ (.snoc β A) b (coprod (coprod B A) A))
    (γ : CtxDen Γ) (ρ : BoundDen β) :
    Simulates (Deriv.iterCodiagonal ha hb) γ ρ :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.NativeFeedback.iterCodiagonal ha hb γ ρ

theorem iterNaturality (ha : HasType Instr Γ β a A)
    (hb : HasType Instr Γ (.snoc β A) b (coprod B A))
    (hc : HasType Instr Γ (.snoc β B) c C)
    (γ : CtxDen Γ) (ρ : BoundDen β) :
    Simulates (Deriv.iterNaturality ha hb hc) γ ρ :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.NativeFeedback.iterNaturality ha hb hc γ ρ

theorem observations_of_simulates {ha : HasType Instr Γ β a A} {ht : HasType Instr Γ β t A}
    {d : Deriv (⊥ : Bool) Γ ha ht} {γ : CtxDen Γ} {ρ : BoundDen β}
    (h : Simulates d γ ρ) : SameObservations d γ ρ :=
  Pointed.MutuallySimulates.observations h

theorem iterCodiagonal_observations (ha : HasType Instr Γ β a A)
    (hb : HasType Instr Γ (.snoc β A) b (coprod (coprod B A) A))
    (γ : CtxDen Γ) (ρ : BoundDen β) :
    SameObservations (Deriv.iterCodiagonal ha hb) γ ρ :=
  observations_of_simulates (iterCodiagonal ha hb γ ρ)

theorem iterNaturality_observations (ha : HasType Instr Γ β a A)
    (hb : HasType Instr Γ (.snoc β A) b (coprod B A))
    (hc : HasType Instr Γ (.snoc β B) c C)
    (γ : CtxDen Γ) (ρ : BoundDen β) :
    SameObservations (Deriv.iterNaturality ha hb hc) γ ρ :=
  observations_of_simulates (iterNaturality ha hb hc γ ρ)

end Silmaril.Isotope.BrookesLetParIter.Divergence.NativeFeedback
