module

public import Silmaril.Logic.ACL2.X86Run.Status.Timestamp.Check
import Silmaril.Logic.ACL2.X86Run.Status.InhibitWriter.Thms
import Silmaril.Logic.ACL2.X86Run.WithStep.PackedSetters.Thms
import Silmaril.Logic.ACL2.Standard.BitSelection.Thms

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.Timestamp

open Standard Object

theorem read_equation (state : Object) :
    read state = eval Source.readFormals Source.read (by decide) (fun _ => state) := rfl

theorem readA_equation (state : Object) :
    read state = eval Source.readAFormals Source.readA (by decide) (fun _ => state) := rfl

theorem read_of_rejected (state : Object) (h : recordP AppView.primitives state = false) :
    read state = integer 0 :=
  AppView.persistentRead_of_not_recordP field nil state h

theorem write_equation (value state : Object) :
    write value state = eval Source.writeFormals Source.write (by decide) ![value, state] := rfl

theorem writeA_equation (value state : Object) :
    write value state = eval Source.writeAFormals Source.writeA (by decide) ![value, state] := rfl

theorem fixCase_equation (value : Object) :
    selectedFix field value =
      eval Source.fixFormals Source.fixCase (by decide) (fun _ => value) := rfl

theorem nfix_equation (value : Object) :
    value.nfix = eval Source.nfixFormals Source.nfix (by decide) (fun _ => value) :=
  X86Run.WithStep.PackedSetters.nfix_equation value

theorem narrow_equation (value : Object) :
    narrow value = eval Source.narrowFormals Source.narrow (by decide) (fun _ => value) := rfl

theorem narrow_range (value : Object) :
    0 ≤ (narrow value).integerFix ∧ (narrow value).integerFix < (2 : Int)^64 :=
  loghead_range (integer 64) value

/-- Exact translated timestamp phase with its continuation returning the updated state. -/
theorem advance_equation (state : Object) :
    advance state = eval Source.advanceFormals Source.advance (by decide) (fun _ => state) := rfl

end Silmaril.Logic.ACL2.X86Run.Status.Timestamp
