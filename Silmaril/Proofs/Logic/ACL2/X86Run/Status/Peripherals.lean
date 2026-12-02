module

public import Silmaril.Logic.ACL2.X86Run.Status.Peripherals.Check
import Silmaril.Logic.ACL2.Standard.Objects.Thms
import Silmaril.Logic.ACL2.Standard.FixedLayout.Thms

@[expose] public section

namespace Silmaril.Proofs.Logic.ACL2.X86Run.Status.Peripherals

open Silmaril.Logic.ACL2.X86Run.Status
open Silmaril.Logic.ACL2.X86Run.Status.Peripherals
open Silmaril.Logic.ACL2.Standard Object

private theorem first_result (state : Object) :
    (integer 0).mvNth (PeripheralTTY.read state) = (PeripheralTTY.read state).car := by
  rw [mvNth_eq_readAt, natRank_integer]
  cases PeripheralTTY.read state <;> rfl

private theorem second_result (state : Object) :
    (integer 1).mvNth (PeripheralTTY.read state) = (PeripheralTTY.read state).cdr.car := by
  rw [mvNth_eq_readAt, natRank_integer]
  cases PeripheralTTY.read state <;> rfl

section

attribute [local irreducible] PeripheralWrite.byte PeripheralClock.readByte
attribute [local irreducible] PeripheralTTY.read PeripheralTTY.write
attribute [local irreducible] Object.mvNth

private def sourceInput (state : Object) : Object :=
  if ((PeripheralClock.readByte (integer 1019) state).equal (integer 0)).logicalNot = nil then
    let result := PeripheralTTY.read state
    let byte := (integer 0).mvNth result
    let next := (integer 1).mvNth result
    if byte.equal nil = nil then
      PeripheralWrite.byte (integer 1019) (integer 1) (PeripheralWrite.byte (integer 1018) byte next)
    else next
  else state

private def sourceOutput (state : Object) : Object :=
  if ((PeripheralClock.readByte (integer 1017) state).equal (integer 0)).logicalNot.logicalNot = nil then
    PeripheralTTY.write (PeripheralClock.readByte (integer 1016) state)
      (PeripheralWrite.byte (integer 1017) (integer 0) state)
  else state

private theorem input_matches (state : Object) : input state = sourceInput state := by
  simp only [input, sourceInput, first_result, second_result, logicalNot, equal]
  by_cases h : PeripheralClock.readByte (integer 1019) state = integer 0
  · by_cases b : (PeripheralTTY.read state).car = nil <;> simp [h, b, ofBool]
  · simp [h, ofBool]

private theorem output_matches (state : Object) : output state = sourceOutput state := by
  by_cases h : PeripheralClock.readByte (integer 1017) state = integer 0 <;>
    simp [output, sourceOutput, logicalNot, equal, h, ofBool]

attribute [local irreducible] Object.equal Object.logicalNot

set_option maxRecDepth 1024 in
set_option maxHeartbeats 350000 in
private theorem continuation_source (state : Object) :
    evalContinuation state = sourceInput (sourceOutput state) := rfl

theorem continuation_equation (state : Object) :
    input (output state) = evalContinuation state := by
  rw [input_matches, output_matches, continuation_source]

end

end Silmaril.Proofs.Logic.ACL2.X86Run.Status.Peripherals
