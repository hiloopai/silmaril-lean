module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Sequential.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Sequential.Thms
import all Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Defs

namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25

private def first : Place := ⟨(1, -1), [0], 2⟩
private def overlap : Place := ⟨(1, 0), [1], 2⟩
private def remote : Place := ⟨(2, 0), [], 2⟩
private def missing : Place := ⟨(1, 1), [1], 2⟩
private def zero : Place := ⟨(3, -50), [7], 0⟩

private def addressed (protector : Option Protector) : AddressedState where
  heap
    | (1, -1) => some (.integer 42)
    | (1, 0) => some (.pointer (2, 1) [])
    | (1, 1) => some .poison
    | (2, 0) => some (.function "f")
    | (2, 1) => some (.callId 0)
    | _ => none
  forest
    | (1, _) => some (Tree.initial ++ [
        ⟨[0], protector, ⟨.initialized, .active⟩⟩,
        ⟨[1], none, ⟨.lazy, .reserved false⟩⟩])
    | (2, _) => some Tree.initial
    | _ => none
  calls := [0]
  nextTag := 4
  nextCall := 1

private def protectedState : AddressedState := addressed (some ⟨0, .strong⟩)
private def noOtherStep : StepRelation := fun _ _ _ _ => False

-- Values follow address order, and stored poison is a value.
example : ((addressed none).copy first).map Prod.fst =
    some [.integer 42, .pointer (2, 1) []] := rfl

example : ((addressed none).copy overlap).map Prod.fst =
    some [.pointer (2, 1) [], .poison] := rfl

example : (protectedState.copy remote).map Prod.fst =
    some [.function "f", .callId 0] := rfl

-- Zero size skips heap and borrow checks and leaves the state alone.
example : protectedState.copy zero = some ([], protectedState) := rfl

-- A protected foreign access fails despite all heap cells being present.
example : (protectedState.copy first).isSome = true := by decide +kernel
example : protectedState.heap.read overlap = some [.pointer (2, 1) [], .poison] := rfl
example : (protectedState.copy overlap).isSome = false := by decide +kernel
example : protectedState.copy missing = none := rfl

-- The successful overlapping reads bind both values at four steps. The fourth
-- primitive step exposes the continuation without taking a step inside it.
example : ∃ final, Steps (Step noOtherStep) 4
    (adjacentReads "x" "y" first overlap (.conc (.var "x") (.var "y"))) (addressed none)
    (.conc (.val [.integer 42, .pointer (2, 1) []]) (.val [.pointer (2, 1) [], .poison]))
    final := by
  let initial := addressed none
  let next := ((initial.copy first).getD ([], initial)).2
  let final := ((next.copy overlap).getD ([], next)).2
  refine ⟨final, (adjacentReads_four_steps_iff _ _ _ _ _ _ _ _ _ (by decide)).mpr ?_⟩
  refine ⟨[.integer 42, .pointer (2, 1) []], next, [.pointer (2, 1) [], .poison], rfl, rfl, ?_⟩
  simp only [Expr.subst, Result.toExpr, String.reduceEq, ite_true, ite_false]

-- Here the fault is at the third primitive step in one order and the first
-- in the other. Each four-step endpoint set is empty.
example (last : Expr) (final : AddressedState) :
    ¬ Steps (Step noOtherStep) 4 (adjacentReads "x" "y" first overlap (.var "x"))
      protectedState last final := by
  rw [adjacentReads_four_steps_iff _ _ _ _ _ _ _ _ _ (by decide)]
  rintro ⟨v, next, _, readA, readB, _⟩
  have fault : ((protectedState.copy first).bind fun copied => copied.2.copy overlap).isSome =
      false := by decide +kernel
  simp [readA, readB] at fault

example (last : Expr) (final : AddressedState) :
    ¬ Steps (Step noOtherStep) 4 (adjacentReads "y" "x" overlap first (.var "x"))
      protectedState last final := by
  rw [adjacentReads_four_steps_iff _ _ _ _ _ _ _ _ _ (by decide)]
  rintro ⟨_, _, _, readB, _, _⟩
  have fault : (protectedState.copy overlap).isSome = false := by decide +kernel
  simp [readB] at fault

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25
