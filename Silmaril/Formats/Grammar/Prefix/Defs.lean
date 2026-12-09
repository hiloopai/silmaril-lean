module

public import Silmaril.Formats.Tokenization.MonadicPoly

/-! # Ordered byte-prefix combinators

This specializes the existing effect-polymorphic prefix parser to `Option`.
Failure carries no position. Choice retries a failed left branch at its
original input and keeps the first success. If a later continuation fails,
sequence does not revisit an earlier choice. The list-valued tokenization
parser keeps all results, and a consumption-committing parser can suppress the
right branch on a failed left branch that consumed input.

The independent specifications describe the input, value and remainder.
The `ofPrefix` adapter uses tokenization's existing spelling families. Ordered
choice additionally depends on the availability of a left result on the
whole input.
-/

@[expose] public section

namespace Silmaril.Formats.Grammar.Prefix

open Tokenization (Bytes Family Postfix PrefixParser consumeLiteral)

universe u v

abbrev Parser (α : Type u) := PrefixParser Option α

variable {α : Type u} {β : Type v}

/-- Match exactly the given bytes, including the empty literal. -/
def literal (spelling : Bytes) : Parser Bytes :=
  fun input => (consumeLiteral spelling input).map fun rest => (spelling, rest)

/-- Consume one byte that passes the test. -/
def satisfy (test : UInt8 → Bool) : Parser UInt8
  | b :: rest => if test b then some (b, rest) else none
  | [] => none

def oneOf (bytes : Bytes) : Parser UInt8 := satisfy bytes.contains

def noneOf (bytes : Bytes) : Parser UInt8 := satisfy fun b => !bytes.contains b

/-- Consume exactly `n` bytes. Short input fails. -/
def take (n : Nat) : Parser Bytes := fun input =>
  if n ≤ input.length then some (input.take n, input.drop n) else none

/-- Run the continuation on the remainder of the first parser. -/
def bind (p : Parser α) (next : α → Parser β) : Parser β := fun input =>
  match p input with
  | some (value, rest) => next value rest
  | none => none

/-- Try the right branch on the original input whenever the left branch fails. -/
def orElse (p : Parser α) (q : Unit → Parser α) : Parser α := fun input =>
  (p input).orElse fun () => q () input

/-- Repeat greedily until the body fails. A successful step must strictly
decrease the remainder length or the entire repetition fails. The body governs
whether each remainder is a suffix. -/
def many (p : Parser α) (input : Bytes) : Option (List α × Bytes) :=
  match p input with
  | none => some ([], input)
  | some (value, rest) =>
    if rest.length < input.length then
      (many p rest).map fun (values, tail) => (value :: values, tail)
    else none
termination_by input.length

/-- The span is `[0, stop)` relative to the supplied byte list. -/
structure Observation (α : Type u) where
  value : α
  stop : Nat
  rest : Bytes
  deriving DecidableEq, Repr

/-- Expose the remainder and relative byte span. Check the suffix because
`PrefixParser` also admits functions that fabricate a remainder. -/
def observe (p : Parser α) (input : Bytes) : Option (Observation α) := do
  let (value, rest) ← p input
  let stop := input.length - rest.length
  if input.drop stop = rest then some ⟨value, stop, rest⟩ else none

abbrev Spec (α : Type u) := Bytes → α → Bytes → Prop

/-- Exact success correspondence, including the returned value and remainder. -/
def Models (p : Parser α) (spec : Spec α) : Prop :=
  ∀ input value rest, p input = some (value, rest) ↔ spec input value rest

namespace Spec

/-- Interpret a family of spellings as a prefix relation with observable remainder. -/
def ofPrefix (family : Family α) : Spec α :=
  fun input value rest => Postfix (family value) input rest

def literal (spelling : Bytes) : Spec Bytes :=
  ofPrefix fun value consumed => value = spelling ∧ consumed = spelling

def satisfy (test : UInt8 → Prop) : Spec UInt8 :=
  ofPrefix fun value consumed => test value ∧ consumed = [value]

def take (n : Nat) : Spec Bytes :=
  ofPrefix fun value consumed => value.length = n ∧ consumed = value

def bind (p : Spec α) (next : α → Spec β) : Spec β :=
  fun input value rest => ∃ a mid, p input a mid ∧ next a mid value rest

def orElse (p q : Spec α) : Spec α := fun input value rest =>
  p input value rest ∨ ((∀ a mid, ¬ p input a mid) ∧ q input value rest)

/-- Finite greedy repetition with a strictly shorter remainder at every step. -/
inductive Many (p : Spec α) : Spec (List α) where
  | stop {input} : (∀ a rest, ¬ p input a rest) → Many p input [] input
  | step {input mid rest a as} :
    p input a mid → mid.length < input.length → Many p mid as rest →
    Many p input (a :: as) rest

end Spec
end Silmaril.Formats.Grammar.Prefix
