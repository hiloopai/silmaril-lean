module

public import Silmaril.Calculi.Forth.Denotation.Instructions.Defs

/-! # Sequencing the ordinary monadic fold -/

public section
namespace Silmaril.Calculi.Forth.Denotation.Proofs

open Effects

universe v
variable {A N P W : Type} {m : Type → Type v} [Monad m] [LawfulMonad m]
variable (test : A → Bool) (h : HandlerM m A P W) (call : HandlerM m A N W)

theorem block_append (xs ys : Code A N P) (st : Store A W) :
    block test h call (xs ++ ys) st =
      block test h call xs st >>= after (block test h call ys) := by
  induction xs generalizing st with
  | nil => simp [block, after]
  | cons x xs ih =>
    rw [List.cons_append, block, block, bind_assoc]
    apply bind_congr
    intro r
    cases r <;> simp [after, ih]

end Silmaril.Calculi.Forth.Denotation.Proofs
