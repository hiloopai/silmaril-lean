module

public import Silmaril.Proofs.Calculi.Forth.Control.Denotation.Agreement.Scopes

/-! # Compiled expressions preserve their full stateful denotation -/

public section
namespace Silmaril.Calculi.Forth.Control.Denotation.Proofs

open Elgot Isotope Isotope.LambdaSSA.Semantics
open Forth.Denotation (code code_append code_lit code_nil after)

universe v
variable {α Φ W : Type} {m : Type → Type v}
variable [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m]
variable (input : Env α) (instr : Erasure.Primitive (StateT W m) Φ α)

theorem termFramed (a : LambdaSSA.Tm Φ) :
    Framed input instr (term a) .val (fun env => Erasure.term bad instr env a) := by
  induction a <;> intro vs xs w
  case var =>
    simp only [term, stack, Stack.apply, Erasure.term, StateT.run_pure, pure_bind]
  case unit =>
    simp only [term, code_lit, code_nil, Erasure.term, StateT.run_pure, pure_bind]
  case op h =>
    rw [term, code_append, h]
    simp only [Erasure.term, StateT.run_bind, bind_assoc, pure_bind, after, primitive, minimal]
  case inl h | inr h =>
    rw [term, code_append, h]
    simp only [Erasure.term, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind, after,
      stack, Stack.apply]
  case pair ha hb =>
    unfold Framed at ha hb
    simp only [term, code_append, ha, hb, Erasure.term, StateT.run_bind, StateT.run_pure,
      bind_assoc, pure_bind, after, stack, Stack.apply]
  case let₁ ha hb =>
    rw [term, code_append, ha]
    simp only [Erasure.term, StateT.run_bind, bind_assoc, pure_bind, after, bindOne hb]
  case let₂ ha hb =>
    rw [term, code_append, ha]
    simp only [Erasure.term, StateT.run_bind, bind_assoc, pure_bind, after, bindPair hb]
    rfl
  case case ha hl hr =>
    rw [term, code_append, ha]
    simp only [Erasure.term, StateT.run_bind, bind_assoc, pure_bind, after, split hl hr]
    rfl
  case abort ha =>
    rw [term, code_append, ha]
    simp only [Erasure.term, StateT.run_bind, bind_assoc, pure_bind, after, stack, Stack.apply]
    simp only [bad, StateT.run, ITree.Interpret.bottom_bind]

end Silmaril.Calculi.Forth.Control.Denotation.Proofs
