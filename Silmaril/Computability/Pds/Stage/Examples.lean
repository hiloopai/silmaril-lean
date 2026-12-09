module

public import Silmaril.Computability.Pds.Stage.Thms

/-!
# The Boolean stage and the sequencing lemma, run

The machine is executed by the kernel, from the `Turing.initList` configuration the
`Program` wrapper uses, and the sequencing lemma is exercised on a two-chunk run.
-/

@[expose] public section

namespace Silmaril.Computability.Pds.Stage.Examples

open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Stage
open Turing

/-- The bits of `u u s`: the unary number two, terminated, two bits per token. -/
def bits2 : List Bool := tokensBits [.u, .u, .s]

example : bits2 = [false, false, false, false, false, true] := by decide

/-! ## From the `Program` initialization path

`Turing.initList bitReader bits2` is the configuration the `Program` wrapper would start on
these bits, and the stage runs from it. -/

example : (Turing.initList bitReader bits2).stk Stack.inp = bits2 := rfl

example : (Turing.initList bitReader bits2).stk Stack.out = ([] : List Unit) := rfl

example : ((runSteps bitProgram 6 (Turing.initList bitReader bits2)).map fun c => c.var)
    = some BitState.accept := by decide

example : ((runSteps bitProgram 6 (Turing.initList bitReader bits2)).map fun c =>
    (c.stk Stack.out).length) = some 2 := by decide

example : ((runSteps bitProgram 6 (Turing.initList bitReader bits2)).map fun c =>
    c.stk Stack.inp) = some ([] : List Bool) := by decide

/-- Exactly six transitions — `2 * 2 + 2` — and a seventh is not available. -/
example : runSteps bitProgram 7 (Turing.initList bitReader bits2) = none := by decide

example : bitRunLength bits2 = 6 := by decide

example : decNatBits bits2 = some (2, []) := by decide

/-! ## The encoded suffix is preserved

With more tokens after the terminator, the stage stops at it and leaves the rest **in its
encoded form** for whatever reads next. -/

example : ((runSteps bitProgram 4
    (bitCfg .start .first (tokensBits [Tok.u, .s, .l]) [])).map fun c => c.stk Stack.inp)
    = some (tokensBits [Tok.l]) := by decide

example : ((runSteps bitProgram 4
    (bitCfg .start .first (tokensBits [Tok.u, .s, .l]) [])).map fun c => c.var)
    = some BitState.accept := by decide

example : decNatBits (tokensBits [Tok.u, .s, .l]) = some (1, tokensBits [Tok.l]) := by
  decide

/-! ## Malformed, truncated and odd input

A leading `true` is a rejected token; a single leftover bit is an odd tail; the empty string
is rejected. In each case the specification fails too, and the run is short. -/

example : ((runSteps bitProgram 2 (bitCfg .start .first [true, false] [])).map fun c =>
    bitAccepted c) = some false := by decide

example : ((runSteps bitProgram 2 (bitCfg .start .first [false] [])).map fun c =>
    bitAccepted c) = some false := by decide

example : ((runSteps bitProgram 1 (bitCfg .start .first ([] : List Bool) [])).map fun c =>
    bitAccepted c) = some false := by decide

example : decNatBits [false] = none := by decide

example : decNatBits ([] : List Bool) = none := by decide

/-- The odd tail is read, not skipped: two transitions, and the bound is `|bits| + 2`. -/
example : bitRunLength [false] = 2 := by decide

example : bitRunLength [true, false] = 2 := by decide

/-! ## The sequencing lemma, exercised

A tally read in two chunks: four transitions for two ticks, then six for three, composing to
exactly ten — and the machine is still at the loop label, ready for the next stage. -/

theorem two_chunks (acc : List Unit) :
    RunsTo bitProgram (2 * 2 + 2 * 3)
      (bitCfg .start .first
        (tokensBits (List.replicate 2 Tok.u) ++
          (tokensBits (List.replicate 3 Tok.u) ++ [false, true])) acc)
      (bitCfg .start .first [false, true]
        (List.replicate 3 () ++ (List.replicate 2 () ++ acc))) :=
  RunsTo.trans (bitReader_ticks 2 _ acc) (bitReader_ticks 3 [false, true] _)

/-- The composed run, computed: ten transitions, five ticks, the terminator still unread. -/
example : ((runSteps bitProgram 10 (bitCfg .start .first
    (tokensBits (List.replicate 5 Tok.u) ++ [false, true]) [])).map fun c =>
      ((c.stk Stack.out).length, c.stk Stack.inp, c.l))
    = some (5, [false, true], some BitLabel.first) := by decide

/-- And two more transitions finish the number. -/
example : ((runSteps bitProgram 12 (bitCfg .start .first
    (tokensBits (List.replicate 5 Tok.u) ++ [false, true]) [])).map fun c =>
      (c.var, (c.stk Stack.out).length)) = some (BitState.accept, 5) := by decide

end Silmaril.Computability.Pds.Stage.Examples
