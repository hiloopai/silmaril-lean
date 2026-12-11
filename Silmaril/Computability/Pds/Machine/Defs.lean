module

public import Silmaril.Computability.Pds.Checker.Thms
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.Fintype.Option

/-!
# A checked stack machine for the encoded checker's first stage

[The encoded checker](../Checker/Defs.lean) is charged in a list-cell model, and
[its docs](../../../../docs/projects/computability/pds-encoded-checker.md) name the missing piece: nothing
relates a `Cost.Charged` charge to an actual machine. This module starts that bridge with a
**real machine**: a `Turing.FinTM2` — the model
[`UniformHaltingClock.Program`](../../UniformHaltingClock/Defs.lean) is built on, and the one
`Complexity.EXPTIME` ultimately quantifies over — implementing the decoder's first stage, the
**unary number reader**, with its terminator, rejection and remainder behaviour proved
against [the encoded topic's](../Encode/Defs.lean) `decNat`.

## The machine

Two stacks, four input symbols, **one label**, and the popped symbol as the only state:

```
Γ .inp = Tok,  Γ .out = Unit,  Λ = {scan},  σ = Option Tok
m scan = pop .inp (fun _ v => v)
           (branch (· == some .u)
             (push .out (fun _ => ()) (goto fun _ => scan))
             halt)
```

One label transition consumes one token. A tick is pushed on the output stack per `Tok.u`,
so the output stack **is** the number in unary; the machine halts as soon as it pops
anything else, leaving

* `σ = some Tok.s` exactly when the number was terminated — the reader's accept condition;
* the **unconsumed suffix on the input stack**, which is what makes the stage composable;
* `σ ∈ {none, some Tok.l, some Tok.r}` on a malformed prefix, matching `decNat … = none`.

`Thms.natReader_success` and `Thms.natReader_reject` prove exactly that against `decNat`,
and `Thms.natReader_steps_le` is the **numerical transition bound**: at most
`|input| + 1` label transitions, on valid and malformed input alike.

## Conventions, kept apart

`stepsN` below counts **exact** label transitions of `Turing.TM2.step`. It is deliberately
*not* `Turing.TM2OutputsInTime`, whose `Turing.haltList` convention demands the output on
`k₁` with **every other stack empty** and `σ` back at the initial state: a composable stage
must leave its remainder on the input stack, so that convention cannot describe it. The
distinction from the `Program` initializer is sharper still: `Program` requires
`Bool ≃ Γ k₀` and starts from `Turing.initList tm ((encoding.word n).map inputSymbol)` — the
**binary word of a natural number** — whereas this machine's input alphabet is the
four-token one. `tokenBits`/`bitsToken` below are the fixed coding between them, with a
proved roundtrip and a length bound (`Thms.bitsToken_tokenBits`,
`Thms.length_tokenBits`), so a `Program`-level composition is a bit-pair decoding stage
away. That stage, the work-list operations, the fuel arithmetic, the allocation and the
simulation overhead are **not** built here; see
[docs/projects/computability/pds-machine-bridge.md](../../../../docs/projects/computability/pds-machine-bridge.md).

**No complexity-class claim.** A single verified stage with a step bound is not a decider;
`Complexity.EXPTIME` needs the whole checker as a `Program` with a charged clock.
-/

@[expose] public section

namespace Silmaril.Computability.Pds.Machine

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Turing

/-- The four input tokens are finitely many, which the machine model requires of its input
alphabet. -/
instance : Fintype Tok where
  elems := {.u, .s, .l, .r}
  complete := by intro x; cases x <;> simp

/-- The machine's two stacks: the input token stack, and the output stack carrying the
number read, in unary. -/
inductive Stack where
  /-- The input stack: the token string, head first. -/
  | inp
  /-- The output stack: one tick per unit of the number read. -/
  | out
  deriving DecidableEq, Repr

instance : Fintype Stack where
  elems := {.inp, .out}
  complete := by intro x; cases x <;> simp

/-- The machine's one label. -/
inductive Label where
  /-- Pop a token and dispatch on it. -/
  | scan
  deriving DecidableEq, Repr

instance : Fintype Label where
  elems := {.scan}
  complete := by intro x; cases x; simp

/-- The stack alphabets: tokens in, ticks out. Reducible, so that the machine's
configurations typecheck transparently in proofs. -/
@[reducible] def alphabet : Stack → Type
  | .inp => Tok
  | .out => Unit

instance : Fintype (alphabet .inp) := inferInstanceAs (Fintype Tok)

instance : DecidableEq (alphabet .inp) := inferInstanceAs (DecidableEq Tok)

instance : DecidableEq (alphabet .out) := inferInstanceAs (DecidableEq Unit)

/-- The program: pop a token; on `u` push a tick and loop; otherwise halt, with the popped
token (or `none` at the end of the input) left in the state. -/
def program : Label → TM2.Stmt alphabet Label (Option Tok) := fun _ =>
  TM2.Stmt.pop .inp (fun _ v => v)
    (TM2.Stmt.branch (fun s => s == some Tok.u)
      (TM2.Stmt.push .out (fun _ => ()) (TM2.Stmt.goto fun _ => .scan))
      TM2.Stmt.halt)

/-- **The unary number reader, as a bundled machine.** Input stack `inp`, output stack
`out`. -/
def natReader : FinTM2 where
  K := Stack
  k₀ := .inp
  k₁ := .out
  Γ := alphabet
  Λ := Label
  main := .scan
  σ := Option Tok
  initialState := none
  m := program

/-- A running configuration of the reader: the scan label, an arbitrary incoming state —
the program discards it — the remaining tokens on `inp` and whatever has already been
produced on `out`. This is the **standalone** convention of the stage. -/
def cfgAt (v : Option Tok) (ts : List Tok) (acc : List Unit) :
    TM2.Cfg alphabet Label (Option Tok) where
  l := some .scan
  var := v
  stk k := match k with
    | .inp => ts
    | .out => acc

/-- The configuration the stage is entered in. -/
def config (ts : List Tok) (acc : List Unit) : TM2.Cfg alphabet Label (Option Tok) :=
  cfgAt none ts acc

/-- The halted configuration the reader stops in: no label, the popped token in the state,
the unconsumed suffix on the input stack and the ticks on the output stack. -/
def haltCfg (v : Option Tok) (ts : List Tok) (acc : List Unit) :
    TM2.Cfg alphabet Label (Option Tok) where
  l := none
  var := v
  stk k := match k with
    | .inp => ts
    | .out => acc

/-- Exactly `n` label transitions, or `none` if the machine halts first. -/
def stepsN : Nat → TM2.Cfg alphabet Label (Option Tok) →
    Option (TM2.Cfg alphabet Label (Option Tok))
  | 0, c => some c
  | n + 1, c => (TM2.step program c).bind (stepsN n)

/-- The number of label transitions the reader takes: the leading ticks, and the token that
stops it. -/
def runLength (ts : List Tok) : Nat := (ts.takeWhile fun t => t == Tok.u).length + 1

/-- The machine has halted. -/
def halted (c : TM2.Cfg alphabet Label (Option Tok)) : Bool := (TM2.step program c).isNone

/-- The reader's answer: the number was terminated. -/
def accepted (c : TM2.Cfg alphabet Label (Option Tok)) : Bool := c.var == some Tok.s

/-! ## The coding of tokens into bits

`Program` takes its input through `Bool ≃ Γ k₀`, so a `Program`-level composition needs the
tokens as bits. Two bits per token, fixed here, with a proved roundtrip and length bound. -/

/-- A token as two bits. -/
def tokenBits : Tok → List Bool
  | .u => [false, false]
  | .s => [false, true]
  | .l => [true, false]
  | .r => [true, true]

/-- A token string as bits. -/
def tokensBits (ts : List Tok) : List Bool := ts.flatMap tokenBits

/-- Read a token string back from bits, pair by pair; an odd tail is a failure. -/
def bitsToken : List Bool → Option (List Tok)
  | [] => some []
  | false :: false :: bs => (bitsToken bs).map fun ts => Tok.u :: ts
  | false :: true :: bs => (bitsToken bs).map fun ts => Tok.s :: ts
  | true :: false :: bs => (bitsToken bs).map fun ts => Tok.l :: ts
  | true :: true :: bs => (bitsToken bs).map fun ts => Tok.r :: ts
  | [_] => none

end Silmaril.Computability.Pds.Machine
