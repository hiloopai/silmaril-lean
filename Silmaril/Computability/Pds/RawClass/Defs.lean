module

public import Silmaril.Computability.Pds.Represent.Defs
public import Silmaril.Computability.Pds.Raw.Defs
public import Silmaril.Computability.Pds.Stage.Defs

/-!
# The raw PDS language, and what a raw solver still owes

[`Represent`](../Represent/Defs.lean) turns a decider on raw bit lists into a `Complexity`
statement about numbers. This module names the raw language the PDS pipeline is meant to
decide, and states the **missing solver** as a proposition rather than a theorem.

## The raw reachability language

`rawReach bs` holds when `bs` decodes completely (`Raw.rawQuery`: the bit-pair coding, then
`Encode.decQuery`) to a query that passes `Checker.valid` and whose queried configuration
reaches the target automaton's configuration set. It is the raw-bit form of
`Checker.decideEncodedReach`, the charged list-model checker (`Thms.rawReach_iff_checker`).

## The open obligation

`Task.rawSolver` is `HasRawTimeDecider .exponential rawReach`: one fixed finite TM2 program,
started on the raw bits themselves, halting on **every** raw list with the exact answer within
`2 ^ (c · (|bs| + 1) ^ d)` transitions. **Nothing here proves it.** The raw parser and packer
cover the first two fields, and the prepared saturation machine starts from a packed frame, but
no finite-stack program executes the whole raw solver yet, and no running-time theorem for one
exists. Every class statement about `rawReach` in this topic takes `Task.rawSolver` as a
hypothesis.

## A satisfied instance of the interface

So that the interface is not vacuous, `bitProgram` packages the existing Boolean-input unary
reader `Stage.bitReader` as a `Program`. Its raw language `unaryHead` — "the bits begin with a
terminated unary number" — has a proved linear-time raw decider, and therefore an unconditional
`Complexity.P` and `Complexity.EXPTIME` statement through the bridge.
-/

@[expose] public section

namespace Silmaril.Computability.Pds.RawClass

open Silmaril.Computability
open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Represent
open Silmaril.Computability.UniformHaltingClock

/-- Raw bits that decode to a valid query whose queried configuration reaches the target set. -/
def rawReach (bs : List Bool) : Prop :=
  ∃ q, Raw.rawQuery bs = some q ∧ Checker.valid q = true ∧
    q.system.Reaches (Saturation.configSet q.automaton) (Checker.queryConfig q)

/-- **Open:** a single-exponential raw solver on actual finite stacks. Stated, not proved. -/
def Task.rawSolver : Prop := HasRawTimeDecider .exponential rawReach

/-- Raw bits that begin with a terminated unary number in the two-bits-per-token coding. -/
def unaryHead (bs : List Bool) : Prop := (Stage.decNatBits bs).isSome = true

/-- Both of the reader's stack alphabets are finite. -/
@[instance_reducible] def bitAlphabetFinite : ∀ k, Fintype (Stage.bitAlphabet k)
  | .inp => inferInstanceAs (Fintype Bool)
  | .out => inferInstanceAs (Fintype Unit)

/-- The Boolean-input unary reader as a `Program`: identity input coding, accepting state as
the answer. -/
def bitProgram : Program where
  tm := Stage.bitReader
  finiteAlphabet := bitAlphabetFinite
  inputSymbol := Equiv.refl Bool
  answer := fun (s : Stage.BitState) => s == Stage.BitState.accept

end Silmaril.Computability.Pds.RawClass

end
