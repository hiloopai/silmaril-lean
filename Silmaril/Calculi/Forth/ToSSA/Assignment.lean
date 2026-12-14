module

public import Silmaril.Calculi.Forth.ToSSA.Model

/-! # Interpreting opcodes with Forth's existing prefix handlers -/

@[expose] public section
namespace Silmaril.Calculi.Forth.ToSSA

open Typed Isotope Isotope.LambdaSSA.Semantics Premonoidal

variable {A P T : Type} (S : Spec A P T) [∀ t a, Decidable (S.cell t a)]

/-- Check every cell and the final unit before calling a typed primitive. -/
def unpack : (i : Shape T) → Value A → Option (Stack S i)
  | [], .unit => some Data.empty
  | t :: i, .pair (.atom a) v =>
    if ok : S.cell t a then (Data.cons ⟨a, ok⟩) <$> unpack i v else none
  | _, _ => none

universe v
variable {S} {m : Type → Type v} [Monad m]

/-- Translate the instruction interface alone. Malformed operands go to
the caller's fallback. The argument of a primitive is its declared prefix. -/
def assignment (test : A → Bool)
    (h : ∀ p (e : Effect T), S.prim p e → Stack S e.input → m (Stack S e.output))
    (bad : m (Value A)) : Erasure.Primitive m (Op S) A
  | .lit a, .unit => pure (.atom a)
  | .test t _, .atom a => if S.cell t a then pure (decision (test a)) else bad
  | .prim p e ok, v =>
    match unpack S e.input v with
    | some x => encode <$> h p e ok x
    | none => bad
  | _, _ => bad

end Silmaril.Calculi.Forth.ToSSA
