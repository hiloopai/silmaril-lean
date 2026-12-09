module

public import Silmaril.Computability.Pds.Represent.Thms
public import Silmaril.Computability.Pds.RawClass.Defs

/-!
# The representation and the wrapper, computed

The sentinel coding on small lists, and the wrapper around the Boolean-input unary reader,
stepped by the kernel from its `Turing.initList` configuration.
-/

@[expose] public section

namespace Silmaril.Computability.Pds.Represent.Examples

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Represent
open Silmaril.Computability.Pds.RawClass

/-! ## The coding

`encodeBits` reads the list least significant bit first and puts a `1` above it. -/

example : encodeBits [] = 1 := by decide
example : encodeBits [false] = 2 := by decide
example : encodeBits [true] = 3 := by decide
example : encodeBits [false, true] = 6 := by decide
example : encodeBits [true, false, false] = 9 := by decide

/-- Trailing `false` bits survive, which `Nat.bits` alone could not represent. -/
example : encodeBits [true, false] ≠ encodeBits [true] := by decide

example : (encodeBits [false, true, false]).bits = [false, true, false, true] :=
  bits_encodeBits _

example : decodeBits 0 = none := by decide
example : decodeBits 6 = some [false, true] := (decodeBits_eq_some_iff 6 _).mpr (by decide)

/-! ## The wrapper around the unary reader

`bits2` is `u u s`: the unary number two. The wrapper is started on the bits of
`encodeBits bits2`, which are `bits2 ++ [true]`. -/

def bits2 : List Bool := [false, false, false, false, false, true]

/-- The `Program` path really starts the wrapper on `bits2 ++ [true]`. -/
example : ((wrap bitProgram).machine .binary).initial (encodeBits bits2) =
    Turing.initList (wrap bitProgram).tm (bits2 ++ [true]) := by
  change Turing.initList _ ((encodeBits bits2).bits.map _) = _
  rw [bits_encodeBits]
  exact congrArg _ (List.map_id _)

/-- What the wrapper reports after `k` transitions: still running, or halted with an answer. -/
def observe (bs : List Bool) (k : Nat) : Option (Option Bool) :=
  (Stage.runSteps (wrap bitProgram).tm.m k (Turing.initList (wrap bitProgram).tm bs)).map
    fun c => if c.l.isNone then some ((wrap bitProgram).answer c.var) else none

/-- `stripCost 6 = 16` stripping transitions, then the reader's six: halted, accepting, at 22. -/
example : observe (bits2 ++ [true]) 21 = some none := by decide
example : observe (bits2 ++ [true]) 22 = some (some true) := by decide
example : observe (bits2 ++ [true]) 23 = none := by decide

/-- A rejected raw list: `true true` is a tag, not a number. Strip in 8, reject in 2. -/
example : observe ([true, true] ++ [true]) 10 = some (some false) := by decide
example : observe ([true, true] ++ [true]) 11 = none := by decide

/-- The empty raw list (the number `1`): strip in 4, the reader rejects in 1. -/
example : observe [true] 5 = some (some false) := by decide

/-- The number `0`: the wrapper halts in `drop` after two transitions, answering `false`. -/
example : observe [] 2 = some (some false) := by decide
example : observe [] 3 = none := by decide

end Silmaril.Computability.Pds.Represent.Examples

end
