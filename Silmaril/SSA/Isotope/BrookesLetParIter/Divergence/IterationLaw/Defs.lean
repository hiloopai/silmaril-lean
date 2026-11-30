module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Lowering.Defs
public import Silmaril.SSA.Isotope.LetParIter.Equations.Defs

/-! # Exact typed iteration-law endpoints -/

@[expose] public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence.IterationLaw

open LetParIter.Typing
open LetIter.ProofRelevant.Semantics
open Silmaril.Semantics.Brookes.Divergence

/-- Run the seed once and feed right body results back into the loop. -/
def loop {A B : Type} (seed : Lowered A) (body : A → Lowered (B ⊕ A)) : Lowered B :=
  ⟨_, .inl seed.entry,
    seed.machine.iterateMachines (fun a => (body a).machine) (fun a => (body a).entry)⟩

/-- Bind the seed result and start the loop with a seed that returns it immediately. -/
def bindLoop {A B : Type} (seed : Lowered A) (body : A → Lowered (B ⊕ A)) : Lowered B :=
  seed.bind fun a => loop (.returning a) body

/-- Execute the first body explicitly, entering feedback on its continue arm. -/
def unfoldLoop {A B : Type} (seed : Lowered A) (body : A → Lowered (B ⊕ A)) : Lowered B :=
  seed.bind fun a => (body a).bind fun
    | .inl b => .returning b
    | .inr next => loop (.returning next) body

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n : Nat}
  {β : BoundCtx SCType n} {a : LetParIter.Tm ν Instr n} {b : LetParIter.Tm ν Instr (n + 1)}
  {A B : SCType}

/-- The seeded iteration on the left of both generators. -/
def folded (da : Parallel.Derivation Instr Γ β a A)
    (db : Parallel.Derivation Instr Γ (.snoc β A) b (coprod B A)) :=
  Parallel.Derivation.iter (h := rfl) da db

/-- The right endpoint of `LetParIter.Equiv.iterBind`. -/
def bound (da : Parallel.Derivation Instr Γ β a A)
    (db : Parallel.Derivation Instr Γ (.snoc β A) b (coprod B A)) :=
  Parallel.Derivation.let₁ da (.iter (h := rfl) newest (underBinder db))

/-- The right endpoint of `LetParIter.Equiv.iterFixpoint`. -/
def unfolded (da : Parallel.Derivation Instr Γ β a A)
    (db : Parallel.Derivation Instr Γ (.snoc β A) b (coprod B A)) :=
  Parallel.Derivation.let₁ da (.case (h := LetParIter.hasCase) db newest
    (.iter (h := rfl) newest (underBinder (underBinder db))))

/-- The right endpoint of `LetParIter.Equiv.iterUniformity`. -/
def mapped {h b' : LetParIter.Tm ν Instr (n + 1)} {A' : SCType}
    (da : Parallel.Derivation Instr Γ β a A)
    (dh : Parallel.Derivation Instr Γ (.snoc β A) h A')
    (db' : Parallel.Derivation Instr Γ (.snoc β A') b' (coprod B A')) :=
  Parallel.Derivation.iter (h := rfl) (.let₁ da dh) db'

end Silmaril.Isotope.BrookesLetParIter.Divergence.IterationLaw
