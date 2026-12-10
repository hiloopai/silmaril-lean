module

public import Silmaril.Computability.Pds.Cost.Thms
public import Silmaril.Computability.MeasuredFamily.Defs

/-!
# A finite encoding of the solver's query

[The charged cost model](../Cost/Defs.lean) bounds the solver's charge by a `size`
parameter and leaves the atom-comparison charge `cmp` open. Both are assumptions about the
input; this module makes them explicit by **encoding the query into a finite alphabet** and
bounding every size parameter by the encoded length.

## The alphabet, and why it is unary

Four tokens: a tick, a number terminator, and the two tags of a sum. Every number — a
state index, a letter index, and **every list length** — is written in **unary**. That is
deliberate: with binary counts a short input could ask for exponentially many ambient
states, and then a bound "single exponential in the number of states" would say nothing
about the input length. Here

```
(encNat n).length = n + 1
```

so every index and every list length is bounded by the encoded length, and
`Thms.size_le_length` bounds the whole `size` parameter by it.

## The format

Each list is **length-prefixed in unary** and then its elements are concatenated, which is
what lets every decoder recurse structurally — on the token list for a number, on the
prefixed count for a list — with no well-founded recursion. The decoders are partial
(`Option`) and **consume their input exactly**: `Thms.decQuery_sound` proves that a string
the decoder accepts *is* the encoding of what it returns, so the format is unambiguous and
the encoder is injective.

## Invalid strings

`decQuery` returns `none` on a string that is not an encoding, and `Query.wellFormed` is a
decidable check of the structural hypotheses the solver needs — the edge list deduplicated,
every edge drawn from the declared states and letters with a canonical obligation list, and
every rule's source and popped symbol declared. `decideEncoded` is total: it answers
`false` on a string that fails to decode or fails the check (`Thms.decideEncoded_eq_false_of_none`,
`Thms.decideEncoded_eq_false_of_not_wellFormed`).

**That convention is a convention**, not a claim: it says invalid strings are outside the
language, nothing about hardness or about the language being characterized. See
[docs/projects/computability/pds-encoded-input.md](../../../../docs/projects/computability/pds-encoded-input.md).
-/

@[expose] public section

namespace Silmaril.Computability.Pds.Encode

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Saturation
open Silmaril.Computability.Pds.Solver
open Silmaril.Computability.Pds.Cost

/-- The fixed finite input alphabet: a unary tick, a number terminator, and the two tags of
a sum. -/
inductive Tok where
  /-- One unit of a unary number. -/
  | u
  /-- The end of a unary number. -/
  | s
  /-- The left tag of a sum: a control location. -/
  | l
  /-- The right tag of a sum: an auxiliary state. -/
  | r
  deriving DecidableEq, Repr

/-! ## Numbers, in unary -/

/-- A number in unary, terminated. -/
def encNat (n : Nat) : List Tok := List.replicate n .u ++ [.s]

/-- Read a unary number. -/
def decNat : List Tok → Option (Nat × List Tok)
  | .u :: ts => (decNat ts).map fun p => (p.1 + 1, p.2)
  | .s :: ts => some (0, ts)
  | _ => none

/-! ## States -/

/-- A solver state: a tagged index. -/
def encState : (Nat ⊕ Nat) → List Tok
  | Sum.inl i => .l :: encNat i
  | Sum.inr j => .r :: encNat j

/-- Read a solver state. -/
def decState : List Tok → Option ((Nat ⊕ Nat) × List Tok)
  | .l :: ts => (decNat ts).map fun p => (Sum.inl p.1, p.2)
  | .r :: ts => (decNat ts).map fun p => (Sum.inr p.1, p.2)
  | _ => none

/-! ## Lists, length-prefixed

The unary length prefix is what makes every decoder structural: a list is read by counting
down the prefix. -/

universe u

variable {α : Type u}

/-- A list: its length in unary, then its elements. -/
def encListWith (f : α → List Tok) (l : List α) : List Tok :=
  encNat l.length ++ l.flatMap f

/-- Read exactly `n` elements. -/
def decCount (d : List Tok → Option (α × List Tok)) : Nat → List Tok → Option (List α × List Tok)
  | 0, ts => some ([], ts)
  | n + 1, ts =>
      match d ts with
      | none => none
      | some (a, ts') =>
          match decCount d n ts' with
          | none => none
          | some (as, ts'') => some (a :: as, ts'')

/-- Read a length-prefixed list. -/
def decListWith (d : List Tok → Option (α × List Tok)) (ts : List Tok) :
    Option (List α × List Tok) :=
  match decNat ts with
  | none => none
  | some (n, ts') => decCount d n ts'

/-! ## The query's components -/

/-- A rule target: its location and its replacement word. -/
def encTarget (tg : Target Nat Nat) : List Tok :=
  encNat tg.location ++ encListWith encNat tg.push

/-- Read a rule target. -/
def decTarget (ts : List Tok) : Option (Target Nat Nat × List Tok) :=
  match decNat ts with
  | none => none
  | some (loc, ts') =>
      match decListWith decNat ts' with
      | none => none
      | some (push, ts'') => some (⟨loc, push⟩, ts'')

/-- A rule: its source, the symbol it pops, and its targets. -/
def encRule (r : Rule Nat Nat) : List Tok :=
  encNat r.source ++ encNat r.pop ++ encListWith encTarget r.targets

/-- Read a rule. -/
def decRule (ts : List Tok) : Option (Rule Nat Nat × List Tok) :=
  match decNat ts with
  | none => none
  | some (src, ts') =>
      match decNat ts' with
      | none => none
      | some (pop, ts'') =>
          match decListWith decTarget ts'' with
          | none => none
          | some (targets, ts₃) => some (⟨src, pop, targets⟩, ts₃)

/-- An automaton edge: its source, the letter it reads, and its obligation list. -/
def encEdge (e : Edge (Nat ⊕ Nat) Nat) : List Tok :=
  encState e.source ++ encNat e.letter ++ encListWith encState e.targets

/-- Read an automaton edge. -/
def decEdge (ts : List Tok) : Option (Edge (Nat ⊕ Nat) Nat × List Tok) :=
  match decState ts with
  | none => none
  | some (src, ts') =>
      match decNat ts' with
      | none => none
      | some (letter, ts'') =>
          match decListWith decState ts'' with
          | none => none
          | some (targets, ts₃) => some (⟨src, letter, targets⟩, ts₃)

/-! ## The query -/

/-- A reachability query for the solver, over indexed states and letters: the ambient
states, the letters, the system's rules, the target automaton's edges and final states, and
the configuration asked about. The fuel is **not** an input: the solver is run at the
provably sufficient `Solver.fixFuel` computed from the decoded query. -/
structure Query where
  /-- The ambient states, enumerated. -/
  states : List (Nat ⊕ Nat)
  /-- The stack alphabet, enumerated. -/
  letters : List Nat
  /-- The system's rules. -/
  rules : List (Rule Nat Nat)
  /-- The target automaton's edges. -/
  edges : List (Edge (Nat ⊕ Nat) Nat)
  /-- The target automaton's final states. -/
  final : List (Nat ⊕ Nat)
  /-- The state the query asks about. -/
  queryState : Nat ⊕ Nat
  /-- The stack the query asks about. -/
  stack : List Nat
  deriving DecidableEq, Repr

/-- The system of a query. -/
def Query.system (q : Query) : System Nat Nat := ⟨q.rules⟩

/-- The target automaton of a query. -/
def Query.automaton (q : Query) : Automaton (Nat ⊕ Nat) Nat :=
  { edges := q.edges, final := q.final }

/-- The size parameter of a query, in the sense of [the charged model](../Cost/Defs.lean). -/
def Query.size (q : Query) : Nat :=
  Cost.size q.states q.letters q.system q.automaton q.stack

/-- The fuel the solver is run at: the one the early-stop loop provably never exhausts. -/
def Query.fuel (q : Query) : Nat := Solver.fixFuel q.states q.letters

/-- The query, encoded. -/
def encQuery (q : Query) : List Tok :=
  encListWith encState q.states ++ encListWith encNat q.letters ++
    encListWith encRule q.rules ++ encListWith encEdge q.edges ++
      encListWith encState q.final ++ encState q.queryState ++ encListWith encNat q.stack

/-- Read a query, consuming the whole string: anything left over is a decoding failure, so
each query has exactly one encoding. -/
def decQuery (ts : List Tok) : Option Query :=
  match decListWith decState ts with
  | none => none
  | some (states, ts₁) =>
      match decListWith decNat ts₁ with
      | none => none
      | some (letters, ts₂) =>
          match decListWith decRule ts₂ with
          | none => none
          | some (rules, ts₃) =>
              match decListWith decEdge ts₃ with
              | none => none
              | some (edges, ts₄) =>
                  match decListWith decState ts₄ with
                  | none => none
                  | some (final, ts₅) =>
                      match decState ts₅ with
                      | none => none
                      | some (queryState, ts₆) =>
                          match decListWith decNat ts₆ with
                          | none => none
                          | some (stack, ts₇) =>
                              if ts₇ = [] then
                                some ⟨states, letters, rules, edges, final, queryState,
                                  stack⟩
                              else none

/-! ## Well-formedness

The decidable form of the structural hypotheses the charged bound needs. Every check is a
scan: the candidate-edge hypothesis is **not** checked by enumerating the candidate universe
— which is exponential — but by requiring each edge's obligation list to be already
canonical, which implies it is a sublist of the state list. -/

/-- The structural checks: the edge list deduplicated, every edge drawn from the declared
states and letters with a canonical obligation list, and every rule's source and popped
symbol declared. -/
def Query.wellFormed (q : Query) : Bool :=
  decide q.edges.Nodup &&
    q.edges.all (fun e =>
      decide (e.source ∈ q.states) && decide (e.letter ∈ q.letters) &&
        decide (e.targets = canon q.states e.targets)) &&
      q.rules.all fun r =>
        decide ((Sum.inl r.source : Nat ⊕ Nat) ∈ q.states) && decide (r.pop ∈ q.letters)

/-! ## The decision -/

/-- The charged solver run of a query, at the fuel the loop provably never exhausts. -/
def decideQuery (cmp : Nat) (q : Query) : Charged Bool :=
  solveAndCheckC cmp q.states q.system q.automaton q.fuel q.queryState q.stack

/-- **The decision on an encoded string**, total: a string that does not decode, or decodes
to a query failing the structural checks, is answered `false`. The comparison charge is
left as a parameter here; `Thms` instantiates it. -/
def decideEncodedWith (cmp : Nat) (ts : List Tok) : Bool :=
  match decQuery ts with
  | none => false
  | some q => if q.wellFormed then (decideQuery cmp q).value else false

/-- The decision, with the comparison charge irrelevant to the value. -/
def decideEncoded (ts : List Tok) : Bool := decideEncodedWith 1 ts

/-! ## The shape of the charge bound

`Silmaril.Computability.PolynomialClock.exponentialBudget` is `2 ^ (c · (n + 1) ^ d)`, and at
a linear clock that is `2 ^ (c · n + c)` — the shape `Thms`'s bounds have. These two clocks
name the constants. They are **not** a complexity-class claim: there is no `Program` here. -/

/-- The linear clock whose exponential budget is the charge bound of `Thms`. -/
def chargeClock : Silmaril.Computability.PolynomialClock := ⟨188, by omega, 1⟩

/-- The same with the index comparison charge folded in. -/
def indexChargeClock : Silmaril.Computability.PolynomialClock := ⟨189, by omega, 1⟩

/-- The charge of deciding an encoded string: zero when the string is rejected without
running the solver, and the solver's charge otherwise. **The decoder itself is not
charged** — `decQuery` and `Query.wellFormed` run uncharged here, and
[the docs](../../../../docs/projects/computability/pds-encoded-input.md) say what that leaves open. -/
def encodedCharge (cmp : Nat) (ts : List Tok) : Nat :=
  match decQuery ts with
  | none => 0
  | some q => if q.wellFormed then (decideQuery cmp q).cost else 0

end Silmaril.Computability.Pds.Encode
