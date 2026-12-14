module

public import Silmaril.Calculi.Forth.Control.Denotation.Defs
import Silmaril.Proofs.Calculi.Forth.Control.Denotation.Loop

/-! # The recursive Forth word implements the λSSA block dispatcher -/

public section
namespace Silmaril.Calculi.Forth.Control.Denotation

open Elgot Isotope.LambdaSSA.Semantics
open Interaction (Transfer BlockInput)

universe v
variable {α Φ W : Type} {n : Nat} {m : Type → Type v}
variable [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m]

/-- Agreement for each valid router input suffices even with unbounded feedback.
Outward labels leave the table with its arity subtracted. -/
theorem code_loop (input : Env α) (instr : Erasure.Primitive (StateT W m) Φ α)
    (router : Program α Φ) (xs : List (Cell α)) (body : BlockInput α n → StateT W m (Transfer α))
    (route_eq : ∀ (i : BlockInput α n) w,
      Forth.Denotation.code rules (minimal input instr) router ⟨.jump i.1.val i.2 :: xs, w⟩ =
        ((body i).run w >>= pure ∘ tagged xs))
    (p : Transfer α) (w : W) :
    Forth.Denotation.code rules (minimal input instr) [.call (.loop n router)]
      ⟨.jump p.1 p.2 :: xs, w⟩ = ((dispatchBlocks body p).run w >>= pure ∘ tagged xs) :=
  Proofs.code_loop input instr router xs body route_eq p w

end Silmaril.Calculi.Forth.Control.Denotation
