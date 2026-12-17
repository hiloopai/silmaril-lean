module

import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4EntryFields.Thms
import Silmaril.Logic.ACL2.Standard.BitSelection.Thms
import Silmaril.Logic.ACL2.Standard.IntegerBits.Thms
import all Init.Data.Nat.Bitwise.Basic
import all Mathlib.Data.Nat.Bits

namespace Silmaril.Logic.ACL2.X86Run.WithStep.Pml4EntryFields

open Standard Object

example : Source.observations.all (fun (entry, user, write, xd, userBits, writeBits, xdBits, pdpt) =>
    decide (field 1 2 entry = user ∧ field 1 1 entry = write ∧ field 1 63 entry = xd ∧
      field 1 2 entry = userBits ∧ field 1 1 entry = writeBits ∧ field 1 63 entry = xdBits ∧
      field 40 12 entry = pdpt)) = true := by decide +kernel

private def capture {n : Nat} (args : Fin n → Object) : Object := .ofList (List.ofFn args)

private def ctrl : Control := ![integer 11, integer 12, integer 13, integer 14,
  integer 15, integer 16, integer 17, integer 18]

example : permission capture (integer (-9)) (integer 4100) (integer 20) ctrl =
    .ofList (List.map integer [3, -9, 4100, 1, 0, 0, 11, 12, 13, 14, 15, 16, 17, 18, 20]) := by
  decide +kernel

example : advance capture (integer (-9)) (integer 4100)
    (.ofList [nil, integer 22, integer 23]) (integer 24) ctrl =
    .ofList (List.map integer [-9, 4096, 1, 0, 0, 11, 12, 13, 14, 15, 16, 17, 18, 23]) := by
  decide +kernel

example : advance capture nil nil (.cons (integer 0) nil) (integer 91) ctrl = integer 91 := by
  decide +kernel

example : advance capture nil nil (.cons nil (integer 7)) (integer 91) ctrl =
    .ofList ([nil, integer 0, integer 0, integer 0, integer 0] ++ List.map integer
      [11, 12, 13, 14, 15, 16, 17, 18] ++ [nil]) := by decide +kernel

#print axioms fixTable_equation
#print axioms fixPml4_equation
#print axioms entryUser_equation
#print axioms entryWrite_equation
#print axioms entryExecuteDisable_equation
#print axioms entryPdpt_equation
#print axioms pageUser_equation
#print axioms pageWrite_equation
#print axioms pageExecuteDisable_equation
#print axioms permission_equation
#print axioms advance_equation
#print axioms advance_of_nil
#print axioms partSelectWidthLow_source
#print axioms ash_eq

end Silmaril.Logic.ACL2.X86Run.WithStep.Pml4EntryFields
