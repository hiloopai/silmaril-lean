module

public import Silmaril.Computability.Pds.Machine.Thms

/-!
# The reader machine, run

The machine is executed by the kernel: every claim below is a computation on the actual
`Turing.TM2` step function, not a statement about a model of it.
-/

@[expose] public section

namespace Silmaril.Computability.Pds.Machine.Examples

open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Turing

/-- The input `u u s`: the unary number two, terminated. -/
def two : List Tok := [.u, .u, .s]

/-! ## A terminated number

Three transitions; the state ends at `Tok.s`; two ticks on the output stack; nothing left on
the input stack — and the same number the decoder reads. -/

example : ((stepsN 3 (config two [])).map fun c => c.var) = some (some Tok.s) := by decide

example : ((stepsN 3 (config two [])).map fun c => (c.stk .out).length) = some 2 := by
  decide

example : ((stepsN 3 (config two [])).map fun c => c.stk .inp) = some ([] : List Tok) := by
  decide

example : decNat two = some (2, []) := by decide

/-- It halts after exactly three transitions: a fourth is not available. -/
example : stepsN 4 (config two []) = none := by decide

example : runLength two = 3 := by decide

/-! ## The remainder is left for the next stage

With tokens after the terminator, the reader stops at it and leaves the rest on the input
stack — the property a composition needs. -/

example : ((stepsN 2 (config [Tok.u, .s, .l, .r] [])).map fun c => c.stk .inp)
    = some [Tok.l, Tok.r] := by decide

example : ((stepsN 2 (config [Tok.u, .s, .l, .r] [])).map fun c => c.var)
    = some (some Tok.s) := by decide

example : decNat [Tok.u, .s, .l, .r] = some (1, [Tok.l, Tok.r]) := by decide

/-! ## Malformed input

A wrong tag stops the machine in one transition, unaccepted; a run of ticks with no
terminator runs off the end of the input and is unaccepted; the empty string is unaccepted.
In each case the decoder also fails. -/

example : ((stepsN 1 (config [Tok.l] [])).map fun c => accepted c) = some false := by decide

example : ((stepsN 4 (config [Tok.u, .u, .u] [])).map fun c => accepted c) = some false := by
  decide

example : ((stepsN 4 (config [Tok.u, .u, .u] [])).map fun c => c.var) = some none := by
  decide

example : decNat [Tok.u, .u, .u] = none := by decide

example : ((stepsN 1 (config ([] : List Tok) [])).map fun c => accepted c) = some false := by
  decide

/-- The bound of `Thms.natReader_steps_le`, here: four transitions for a three-token
input. -/
example : runLength [Tok.u, .u, .u] = 4 := by decide

/-! ## The coding into bits -/

example : tokensBits [Tok.u, .s] = [false, false, false, true] := by decide

example : bitsToken (tokensBits [Tok.u, .s, .r, .l]) = some [Tok.u, .s, .r, .l] := by decide

example : (tokensBits two).length = 2 * two.length := by decide

/-- An odd number of bits is not a token string. -/
example : bitsToken [false] = none := by decide

end Silmaril.Computability.Pds.Machine.Examples
