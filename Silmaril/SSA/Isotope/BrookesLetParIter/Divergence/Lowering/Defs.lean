module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Composition.Defs

/-! # Typed lowering of SC LetParIter derivations to shared-store machines -/

@[expose] public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence

open Silmaril.Isotope.LetIter.ProofRelevant.Semantics
open Silmaril.Semantics.Brookes.Divergence

/-- A machine with its own control type and entry, returning values of type `A`. -/
structure Lowered (A : Type) where
  Control : Type
  entry : Control
  machine : Machine Store Control A

namespace Lowered

variable {A B : Type}

def completed (p : Lowered A) : M A :=
  p.machine.completed p.entry

def returning (a : A) : Lowered A :=
  ⟨Unit, (), Machine.returning a⟩

/-- Start the continuation selected by the first machine's typed result. -/
def bind (p : Lowered A) (next : A → Lowered B) : Lowered B :=
  ⟨p.Control ⊕ (Σ a : A, (next a).Control), .inl p.entry,
    p.machine.bind (Machine.indexed fun a => (next a).machine)
      (fun a => ⟨a, (next a).entry⟩)⟩

end Lowered

/-- Lower exact typing evidence at its free and bound environments. Products
evaluate left to right, parallel branches share a store, and iteration feeds
right injections back into the body. The abort continuation has an empty
index, so an execution can only take steps in the operand. -/
def lower {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} :
    {n : Nat} → {β : BoundCtx SCType n} → {t : LetParIter.Tm ν Instr n} → {A : SCType} →
    Parallel.Derivation Instr Γ β t A → CtxDen Γ → BoundDen β → Lowered (value A)
  | _, _, _, _, .fv h, γ, _ => .returning (CtxDen.lookup γ _ h)
  | _, _, _, _, .bv, _, ρ => .returning (BoundDen.get ρ _)
  | _, _, _, _, .op ha, γ, ρ =>
      (lower ha γ ρ).bind fun a => ⟨_, none, Machine.once (instruction _ a)⟩
  | _, _, _, _, .let₁ ha hb, γ, ρ =>
      (lower ha γ ρ).bind fun a => lower hb γ (ρ, a)
  | _, _, _, _, .unit, _, _ => .returning ()
  | _, _, _, _, .pair ha hb, γ, ρ =>
      (lower ha γ ρ).bind fun a => (lower hb γ ρ).bind fun b => .returning (a, b)
  | _, _, _, _, .let₂ ha hb, γ, ρ =>
      (lower ha γ ρ).bind fun ab => lower hb γ ((ρ, ab.1), ab.2)
  | _, _, _, _, .inl ha, γ, ρ =>
      (lower ha γ ρ).bind fun a => .returning (.inl a)
  | _, _, _, _, .inr hb, γ, ρ =>
      (lower hb γ ρ).bind fun b => .returning (.inr b)
  | _, _, _, _, .case he hl hr, γ, ρ =>
      (lower he γ ρ).bind fun
        | .inl a => lower hl γ (ρ, a)
        | .inr b => lower hr γ (ρ, b)
  | _, _, _, _, .abort ha, γ, ρ =>
      (lower ha γ ρ).bind fun e => Empty.elim e
  | _, _, _, _, .iter ha hb, γ, ρ =>
      let seed := lower ha γ ρ
      let body a := lower hb γ (ρ, a)
      ⟨_, .inl seed.entry,
        seed.machine.iterateMachines (fun a => (body a).machine) (fun a => (body a).entry)⟩
  | _, _, _, _, .par ha hb, γ, ρ =>
      let left := lower ha γ ρ
      let right := lower hb γ ρ
      ⟨_, (left.entry, right.entry), left.machine.parallel right.machine⟩
termination_by structural _ _ _ _ d _ _ => d

end Silmaril.Isotope.BrookesLetParIter.Divergence
