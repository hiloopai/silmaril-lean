module

public import Silmaril.SSA.SSAClosurePaths.Defs
public import Mathlib.Data.Stream.Init

/-! # Infinite paths with an ordered history of effects and jumps -/

@[expose] public section

namespace SSA.Closure.Paths

variable {M : Schema} {I : Runtime M} {A Z : Type}

abbrev Tape (I : Runtime M) := Stream' (Action I)

/-- The next instruction that could produce this letter. The response
is already certified by the event's type. -/
def nextHead : Action I → Head I Z
  | none => .jump
  | some e => .ask e.1

/-- Follow a single stream, including the exact response to every
nondeterministic invocation. -/
def Along (p : Process I Z) (t : Tape I) := ∀ n, p (t.take n) = nextHead (t.get n)

/-- A real path together with one common action stream. At each step
a finite word is consumed, then a mandatory internal jump.
The suffixes ensure exact agreement even for eventually silent paths. -/
def Machine.Path (g : Machine I A Z) (a : A) (t : Tape I) :=
  ∃ x : Nat → A, ∃ s : Nat → Tape I, x 0 = a ∧ s 0 = t ∧
    ∀ n, ∃ w, g.Step (x n) w (x (n+1)) ∧
      s n = Stream'.appendStream' w (Stream'.cons none (s (n+1)))

/-- Successful invocations in their execution order up to position n. -/
def history (t : Tape I) (n : Nat) : List (Event I) := (t.take n).filterMap id

end SSA.Closure.Paths
