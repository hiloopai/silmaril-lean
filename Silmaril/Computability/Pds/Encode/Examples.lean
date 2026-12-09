module

public import Silmaril.Computability.Pds.Encode.Thms

/-!
# The encoding, run

One small query, encoded and decided by computation, together with the behaviour on strings
that are not encodings.
-/

@[expose] public section

namespace Silmaril.Computability.Pds.Encode.Examples

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode

/-- A two-state query: the one rule pops the one letter with no obligations, which is the
vacuous rule, and the target automaton accepts the empty stack at the control root. -/
def q0 : Query :=
  { states := [Sum.inl 0, Sum.inr 0]
    letters := [0]
    rules := [⟨0, 0, []⟩]
    edges := []
    final := [Sum.inl 0]
    queryState := Sum.inl 0
    stack := [0] }

/-! ## Roundtrip and well-formedness, computed -/

example : decQuery (encQuery q0) = some q0 := by decide

example : q0.wellFormed = true := by decide

/-! ## The size parameter is well below the encoded length

The encoding is 25 tokens and the size parameter is 8, so the unary format spends several
tokens per unit of size — which is the direction that matters: no short string can request a
large instance. -/

example : (encQuery q0).length = 25 := by decide

example : q0.size = 8 := by decide

example : q0.size ≤ (encQuery q0).length := by decide

/-! ## The decision and its charge, computed

The solver is run at the fuel the early-stop loop provably never exhausts — here 9 — and the
charge with unit comparisons is 67, against a proved bound of `2 ^ (188 · 25 + 188)`. -/

example : q0.fuel = 9 := by decide

example : decideEncoded (encQuery q0) = true := by decide

example : encodedCharge 1 (encQuery q0) = 67 := by decide

/-! ## Strings that are not encodings

A truncated number does not decode, and an unfinished query decodes to nothing: both are
answered `false` and charged nothing. This is the stated convention, not a claim about any
language. -/

example : decQuery [Tok.u] = none := by decide

example : decideEncoded [Tok.u] = false := by decide

example : decideEncoded [Tok.u, Tok.s] = false := by decide

example : encodedCharge 1 [Tok.u, Tok.s] = 0 := by decide

/-- The empty string is not an encoding either. -/
example : decideEncoded [] = false := by decide

/-! ## A query that fails the structural checks

An edge whose source is not among the declared states fails `wellFormed`, so it is answered
`false` without the solver being run — the charged bound never applies to it. -/

/-- The same query with an edge out of an undeclared state. -/
def qBad : Query := { q0 with edges := [⟨Sum.inl 7, 0, []⟩] }

example : qBad.wellFormed = false := by decide

example : decideEncoded (encQuery qBad) = false := by decide

example : encodedCharge 1 (encQuery qBad) = 0 := by decide

end Silmaril.Computability.Pds.Encode.Examples
