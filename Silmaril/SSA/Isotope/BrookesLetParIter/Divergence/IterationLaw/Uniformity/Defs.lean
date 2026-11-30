module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Lowering.Defs
public import Silmaril.SSA.Isotope.LetParIter.Equations.Defs
public import Silmaril.Semantics.Brookes.Divergence.Simulation.Uniformity.Defs

/-! # The ranked square for exact typed iteration uniformity -/

@[expose] public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence.IterationLaw.Uniformity

open LetIter.ProofRelevant.Semantics
open Silmaril.Semantics.Brookes.Divergence

abbrev Bilateral {A : Type} (p q : Lowered A) :=
  Machine.Bilateral.{0,0,0,0,0} p.machine p.entry q.machine q.entry

/-- Relabel the return at the existing entry, leaving machine steps intact. -/
def mapReturn {A B : Type} (p : Lowered A) (f : A → B) : Lowered B :=
  ⟨p.Control, p.entry, p.machine.mapReturn f⟩

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n : Nat}
  {β : BoundCtx SCType n} {a : LetParIter.Tm ν Instr n} {h b b' : LetParIter.Tm ν Instr (n + 1)}
  {A A' B : SCType}

/-- Induction hypothesis for the actual derivations in the uniformity square. -/
abbrev Square
    (dh : Parallel.Derivation Instr Γ (.snoc β A) h A')
    (db : Parallel.Derivation Instr Γ (.snoc β A) b (coprod B A))
    (db' : Parallel.Derivation Instr Γ (.snoc β A') b' (coprod B A'))
    (γ : CtxDen Γ) (ρ : BoundDen β) :=
  ∀ x : value A,
    Nonempty (Bilateral (lower (LetParIter.Typing.uniformityLeft db dh) γ (ρ, x))
      (lower (LetParIter.Typing.uniformityRight db' dh) γ (ρ, x)))

/-- Eliminate evaluation of each pure state-map application at its
known typed result. Ranked matching accounts for all silent schedules. -/
abbrev PureMap (dh : Parallel.Derivation Instr Γ (.snoc β A) h A')
    (γ : CtxDen Γ) (ρ : BoundDen β) (f : value A → value A') :=
  ∀ x : value A, Bilateral (lower dh γ (ρ, x)) (.returning (f x))

/-- Eliminate inlining of the pure map in the exact right side of the square. -/
abbrev Substitution
    (dh : Parallel.Derivation Instr Γ (.snoc β A) h A')
    (db' : Parallel.Derivation Instr Γ (.snoc β A') b' (coprod B A'))
    (γ : CtxDen Γ) (ρ : BoundDen β) (f : value A → value A') :=
  ∀ x : value A,
    Bilateral (lower (LetParIter.Typing.uniformityRight db' dh) γ (ρ, x))
      (lower db' γ (ρ, f x))

/-- The typed interfaces that eliminate evaluation of the pure state map
in the seed and on the continue arm, and pure substitution in the square. -/
structure Normalization
    (da : Parallel.Derivation Instr Γ β a A)
    (dh : Parallel.Derivation Instr Γ (.snoc β A) h A')
    (db : Parallel.Derivation Instr Γ (.snoc β A) b (coprod B A))
    (db' : Parallel.Derivation Instr Γ (.snoc β A') b' (coprod B A'))
    (γ : CtxDen Γ) (ρ : BoundDen β) (f : value A → value A') where
  seed : Bilateral (mapReturn (lower da γ ρ) f) (lower (.let₁ da dh) γ ρ)
  left : ∀ x : value A,
    Bilateral (mapReturn (lower db γ (ρ, x)) (Sum.map id f))
      (lower (LetParIter.Typing.uniformityLeft db dh) γ (ρ, x))
  right : Substitution dh db' γ ρ f

end Silmaril.Isotope.BrookesLetParIter.Divergence.IterationLaw.Uniformity
