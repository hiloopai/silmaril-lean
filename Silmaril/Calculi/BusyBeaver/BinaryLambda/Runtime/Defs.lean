module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Semantics.Defs
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Dedup

/-! # Binary lambda busy beaver time

Size is the length of the entire wire code. Time counts individual leftmost-outermost
β-contractions up to full β-normal form, including contractions under abstractions.
An initially normal closed program takes zero steps.
-/

@[expose] public section

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda

/-- The decoded closed programs whose entire wire codes use at most `n` bits. -/
def closedPrograms (n : Nat) : Finset Term :=
  (((bitWordsUpTo n).filterMap decode).toFinset).filter Closed
where
  /-- Enumerate bit words of length at most the given size. -/
  bitWordsUpTo : Nat → List (List Bool)
    | 0 => [[]]
    | n + 1 =>
      let shorter := bitWordsUpTo n
      [] :: (shorter.map (false :: ·) ++ shorter.map (true :: ·))

/-- The exact runtimes realized by halting closed programs of at most `n` bits. -/
noncomputable def haltingRuntimes (n : Nat) : Finset Nat := by
  classical
  exact ((closedPrograms n).filter Halts).image fun term =>
    if h : Halts term then h.choose else 0

/-- The greatest exact runtime of a halting closed program of at most `n` bits.
Returns zero when there are no halting programs in the size bound. -/
noncomputable def busyBeaver (n : Nat) : Nat := (haltingRuntimes n).sup id

/-- Run at most `fuel` contractions, returning the exact runtime and full normal form.
Returns `none` for open terms and when the budget expires before a normal form is reached. -/
def haltWithin : Nat → Term → Option (Nat × Term)
  | 0, term => atNormalForm term
  | fuel + 1, term =>
    match leftmostStep term with
    | none => atNormalForm term
    | some next => (haltWithin fuel next).map fun (steps, result) => (steps + 1, result)
where
  /-- Recognize a closed term already in full normal form. -/
  atNormalForm (term : Term) : Option (Nat × Term) :=
    if Closed term ∧ BetaNormal term then some (0, term) else none

/-- Decode an entire bit program and run it to full normal form within `fuel` contractions. -/
def haltBitsWithin (fuel : Nat) (bits : List Bool) : Option (Nat × Term) :=
  (decode bits).bind (haltWithin fuel)

end Silmaril.Calculi.BusyBeaver.BinaryLambda
