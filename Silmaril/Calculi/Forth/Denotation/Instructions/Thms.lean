module

public import Silmaril.Calculi.Forth.Denotation.Instructions.Defs
import Silmaril.Proofs.Calculi.Forth.Denotation.Instructions

/-! # Sequencing without recursive calls into a dictionary -/

public section
namespace Silmaril.Calculi.Forth.Denotation

open Effects

universe v
variable {A N P W : Type} {m : Type → Type v} [Monad m] [LawfulMonad m]
variable (test : A → Bool) (h : HandlerM m A P W) (call : HandlerM m A N W)

/-- Ordinary monad laws suffice when calls already have meanings. -/
theorem block_append (xs ys : Code A N P) (st : Store A W) :
    block test h call (xs ++ ys) st =
      block test h call xs st >>= after (block test h call ys) :=
  Proofs.block_append test h call xs ys st

end Silmaril.Calculi.Forth.Denotation
