module

public import Silmaril.Calculi.Forth.Effects.Defs

/-! # Record primitive replies without changing the underlying device -/

@[expose] public section

namespace Silmaril.Calculi.Forth.Variants

open Effects

universe v
variable {m : Type → Type v} [Functor m] {A P W S : Type}

/-- Extend the world with a user-defined accumulator. Record a primitive
when it replies, including on a language fault. Local control does not
touch the accumulator. No record is produced for a blocked request. -/
def instrument (h : HandlerM m A P W) (record : P → Store A W → Reply A W → S → S) :
    HandlerM m A P (W × S) := fun p st =>
  let input := Store.mk st.stack st.world.1
  let attach := fun r =>
    let acc := record p input r st.world.2
    match r with
    | .ok s => Reply.ok ⟨s.stack, (s.world, acc)⟩
    | .error e s => Reply.error e ⟨s.stack, (s.world, acc)⟩
  attach <$> h p input

end Silmaril.Calculi.Forth.Variants
