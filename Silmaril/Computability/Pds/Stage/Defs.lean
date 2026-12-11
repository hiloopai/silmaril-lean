module

public import Silmaril.Computability.Pds.Machine.Thms

/-!
# Machine stages: sequencing, and a Boolean-input unary reader

[The machine bridge](../Machine/Defs.lean) implements the decoder's first stage over the
four-token alphabet. Two things were missing to make it usable: a way to **sequence** stages,
and a stage that reads the **bits** a `UniformHaltingClock.Program` would actually be
started on. This module adds both.

## Sequencing

`runSteps M k c` is exactly `k` label transitions of an arbitrary `Turing.TM2` program, and
`RunsTo M k c c'` says the machine goes from `c` to `c'` in exactly `k` of them.
`Thms.RunsTo.trans` is the **reusable exact-step sequencing lemma**: runs compose and their
counts add. It is stated for an arbitrary machine over arbitrary finite stacks, so any stage
of any machine can use it — including the same stage run twice, which is what the decoder's
length-prefixed list loops are.

The **frame** property that makes stages composable over *shared* stacks is carried by the
stage theorems themselves: each is parameterized by the output stack's existing contents
(`acc`) and leaves them untouched below what it writes.

## The Boolean-input stage

`bitReader` is a `Turing.FinTM2` whose input alphabet **is `Bool`**, so
`Turing.initList bitReader bs` — the initialization the `Program` wrapper uses, with
`inputSymbol : Bool ≃ Γ k₀` the identity — is literally its starting configuration
(`Thms.initList_eq`). It reads the two-bits-per-token coding of
[the machine bridge](../Machine/Defs.lean) **directly**, two bits at a time:

* `false false` — the token `u` — pushes a tick and continues;
* `false true` — the token `s` — halts accepting;
* a leading `true` — the tokens `l`, `r` — halts rejecting;
* an **odd or truncated** tail (one bit, or none) halts rejecting.

So it is the fused bit-pair reader: no separate adapter stage, no scratch stack, and no
reversal — the order of the input is preserved because nothing is ever re-stacked. What is
left on the input stack is the **encoded** suffix, which is what the next stage needs.

`decNatBits` below is its specification at the bit level, and
`Thms.decNatBits_tokensBits` ties that back to [the encoded decoder](../Encode/Defs.lean):
on the bits of a token string it computes exactly what `decNat` computes on the string, with
the remainder re-encoded. `Thms.bitReader_success` gives the **exact** transition count
`2 * n + 2`, and `Thms.bitReader_halts` the halting bound `|bits| + 2` with acceptance iff
the specification succeeds — truncated and malformed inputs included.

## What is deliberately not claimed

`Complexity.InputEncoding` turns a **number** into a word (`binary = Nat.bits`,
`unary = unaryEncodeNat`). `Nat.bits` is not onto `List Bool` — a bit list with a trailing
zero is not the `bits` of any number — so **no roundtrip between arbitrary bit lists and
numbers is claimed here**, and none is used: the stage is initialized from a bit list
directly, which is what `Turing.initList` provides. Making a token string the `word` of a
number needs a sentinel or an explicit word encoding with its own proof; that is open, and
named in [docs/projects/computability/pds-bit-stage.md](../../../../docs/projects/computability/pds-bit-stage.md) along
with the rest of the machine pipeline. **No complexity-class claim.**
-/

@[expose] public section

namespace Silmaril.Computability.Pds.Stage

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Turing

/-! ## Exact-step runs of an arbitrary machine -/

section Generic

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

/-- Exactly `k` label transitions, or `none` if the machine halts first. -/
def runSteps (M : Λ → TM2.Stmt Γ Λ σ) : Nat → TM2.Cfg Γ Λ σ → Option (TM2.Cfg Γ Λ σ)
  | 0, c => some c
  | k + 1, c => (TM2.step M c).bind (runSteps M k)

/-- `RunsTo M k c c'`: the machine goes from `c` to `c'` in exactly `k` transitions. -/
def RunsTo (M : Λ → TM2.Stmt Γ Λ σ) (k : Nat) (c c' : TM2.Cfg Γ Λ σ) : Prop :=
  runSteps M k c = some c'

/-- The machine has halted. -/
def Halted (M : Λ → TM2.Stmt Γ Λ σ) (c : TM2.Cfg Γ Λ σ) : Prop := TM2.step M c = none

end Generic

/-! ## The Boolean-input reader -/

/-- The reader's internal state: nothing read yet, one bit of a pair read, or a verdict. -/
inductive BitState where
  /-- At a pair boundary. -/
  | start
  /-- The first bit of a pair has been read. -/
  | got (b : Bool)
  /-- The number was terminated: accept. -/
  | accept
  /-- The input was not a terminated unary number: reject. -/
  | reject
  deriving DecidableEq, Repr

instance : Fintype BitState where
  elems := {.start, .got false, .got true, .accept, .reject}
  complete := by
    intro x
    cases x with
    | start => simp
    | got b => cases b <;> simp
    | accept => simp
    | reject => simp

/-- The reader's two labels: the first and the second bit of a pair. -/
inductive BitLabel where
  /-- Read the first bit of a pair. -/
  | first
  /-- Read the second bit of a pair. -/
  | second
  deriving DecidableEq, Repr

instance : Fintype BitLabel where
  elems := {.first, .second}
  complete := by intro x; cases x <;> simp

/-- The bit reader's stack alphabets: **bits** in — the alphabet a `Program` is initialized
with — and ticks out. -/
@[reducible] def bitAlphabet : Stack → Type
  | .inp => Bool
  | .out => Unit

instance : Fintype (bitAlphabet .inp) := inferInstanceAs (Fintype Bool)

/-- The program. `first` reads one bit, `second` reads its partner and dispatches: a `u`
pair pushes a tick and returns to `first`; an `s` pair accepts; anything else, including a
truncated pair, rejects. -/
def bitProgram : BitLabel → TM2.Stmt bitAlphabet BitLabel BitState
  | .first =>
      TM2.Stmt.pop .inp
        (fun _ v => match v with
          | none => .reject
          | some b => .got b)
        (TM2.Stmt.branch (fun s => s == .reject) TM2.Stmt.halt
          (TM2.Stmt.goto fun _ => .second))
  | .second =>
      TM2.Stmt.pop .inp
        (fun s v => match s, v with
          | .got false, some false => .start
          | .got false, some true => .accept
          | _, _ => .reject)
        (TM2.Stmt.branch (fun s => s == .start)
          (TM2.Stmt.push .out (fun _ => ()) (TM2.Stmt.goto fun _ => .first))
          TM2.Stmt.halt)

/-- **The Boolean-input unary reader, as a bundled machine.** Its input alphabet is `Bool`,
so `Turing.initList` — the `Program` initialization path — starts it directly. -/
def bitReader : FinTM2 where
  K := Stack
  k₀ := .inp
  k₁ := .out
  Γ := bitAlphabet
  Λ := BitLabel
  main := .first
  σ := BitState
  initialState := .start
  m := bitProgram

/-- A running configuration of the bit reader. -/
def bitCfg (s : BitState) (l : BitLabel) (bs : List Bool) (acc : List Unit) :
    TM2.Cfg bitAlphabet BitLabel BitState where
  l := some l
  var := s
  stk k := match k with
    | .inp => bs
    | .out => acc

/-- A halted configuration of the bit reader. -/
def bitHalt (s : BitState) (bs : List Bool) (acc : List Unit) :
    TM2.Cfg bitAlphabet BitLabel BitState where
  l := none
  var := s
  stk k := match k with
    | .inp => bs
    | .out => acc

/-- The reader's answer. -/
def bitAccepted (c : TM2.Cfg bitAlphabet BitLabel BitState) : Bool := c.var == BitState.accept

/-! ## The bit-level specification

The same recursion as [the encoded decoder's](../Encode/Defs.lean) `decNat`, two bits at a
time. `Thms.decNatBits_tokensBits` proves it agrees with `decNat` through the coding. -/

/-- Read a unary number from a bit string: `00` is a unit, `01` terminates, anything else —
including a truncated pair — fails. -/
def decNatBits : List Bool → Option (Nat × List Bool)
  | false :: false :: bs => (decNatBits bs).map fun p => (p.1 + 1, p.2)
  | false :: true :: bs => some (0, bs)
  | true :: _ :: _ => none
  | [] => none
  | [_] => none

/-- The transitions the bit reader takes: two per `u` pair, two for the pair that stops
it. -/
def bitRunLength : List Bool → Nat
  | false :: false :: bs => bitRunLength bs + 2
  | false :: true :: _ => 2
  | true :: _ :: _ => 2
  | [] => 1
  | [_] => 2

end Silmaril.Computability.Pds.Stage
