module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Lowering.Defs

/-! # Proof-relevant native LetIter lowering for the SC store -/

@[expose] public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence

open LetIter.ProofRelevant.LocallyNameless (HasType)
open LetIter.ProofRelevant.Semantics
open Silmaril.Semantics.Brookes.Divergence

/-- Execute proof-relevant native typing in its free and bound environments.
In particular, a subtyping node executes its operand once and coerces the
returned value in a silent continuation. Iteration feeds the right summand
back into the body on the same shared store. -/
def lowerNative {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} :
    {n : Nat} → {β : BoundCtx SCType n} → {t : LetIter.LocallyNameless.Tm ν Instr n} →
    {A : SCType} → HasType Instr Γ β t A → CtxDen Γ → BoundDen β → Lowered (value A)
  | _, _, _, _, .fv h, γ, _ => .returning (CtxDen.lookup γ _ h)
  | _, _, _, _, .bv, _, ρ => .returning (BoundDen.get ρ _)
  | _, _, _, _, .op ha, γ, ρ =>
      (lowerNative ha γ ρ).bind fun a => ⟨_, none, Machine.once (instruction _ a)⟩
  | _, _, _, _, .let₁ ha hb, γ, ρ =>
      (lowerNative ha γ ρ).bind fun a => lowerNative hb γ (ρ, a)
  | _, _, _, _, .unit, _, _ => .returning ()
  | _, _, _, _, .pair ha hb, γ, ρ =>
      (lowerNative ha γ ρ).bind fun a =>
        (lowerNative hb γ ρ).bind fun b => .returning (a, b)
  | _, _, _, _, .let₂ ha hb, γ, ρ =>
      (lowerNative ha γ ρ).bind fun ab => lowerNative hb γ ((ρ, ab.1), ab.2)
  | _, _, _, _, .inl ha, γ, ρ =>
      (lowerNative ha γ ρ).bind fun a => .returning (.inl a)
  | _, _, _, _, .inr hb, γ, ρ =>
      (lowerNative hb γ ρ).bind fun b => .returning (.inr b)
  | _, _, _, _, .case he hl hr, γ, ρ =>
      (lowerNative he γ ρ).bind fun
        | .inl a => lowerNative hl γ (ρ, a)
        | .inr b => lowerNative hr γ (ρ, b)
  | _, _, _, _, .abort ha, γ, ρ =>
      (lowerNative ha γ ρ).bind fun e => Empty.elim e
  | _, _, _, _, .iter ha hb, γ, ρ =>
      let seed := lowerNative ha γ ρ
      let body a := lowerNative hb γ (ρ, a)
      ⟨_, .inl seed.entry,
        seed.machine.iterateMachines (fun a => (body a).machine) (fun a => (body a).entry)⟩
  | _, _, _, _, .sub ha d, γ, ρ =>
      (lowerNative ha γ ρ).bind fun a => .returning (coerce d a)
termination_by structural _ _ _ _ d _ _ => d

end Silmaril.Isotope.BrookesLetParIter.Divergence
