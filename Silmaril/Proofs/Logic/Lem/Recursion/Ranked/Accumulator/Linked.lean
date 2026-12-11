module

public import Silmaril.Logic.Lem.Recursion.Ranked.Accumulator.Examples
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Classes.Adapter.Defs
import all Silmaril.Logic.Lem.Library.Word.Bodies.Context
import all Init.Data.Repr

public section
namespace Silmaril.Logic.Lem.Recursion.Ranked.Accumulator.Examples.Proofs
open Core Library Word.Bodies
open scoped Shallow
set_option maxRecDepth 60000

variable {base} (s : Word.Representation.Shapes (Scalar.types base)) (isa : Bool)

private def stop (n : Nat) := if decide (n > 0) then false else true
private theorem decrease (n : Nat) (h : stop n = false) : n / 2 < n := by
  cases n <;> simp [stop] at h
  omega

private def loop : Digits := run stop (· / 2)
  (fun n a => eqNatural s (target isa) (n % 2) 1 :: a)
  (fun _ a => Dependencies.reverse s (target isa) a) id decrease

private theorem code : value isa = loop s isa := by cases isa <;> lem_rfl

theorem fixed : digitStep s (target isa) (value isa) = value isa := by
  rw [code s isa]
  funext a n
  have step (f : Digits) : digitStep s (target isa) f a n =
      if decide (n > 0) then f (eqNatural s (target isa) (n % 2) 1 :: a) (n/2)
      else Dependencies.reverse s (target isa) a := by lem_rfl
  rw [step]
  conv_rhs => rw [loop, run]
  unfold stop
  cases decide (n > 0) <;> rfl

end Silmaril.Logic.Lem.Recursion.Ranked.Accumulator.Examples.Proofs
