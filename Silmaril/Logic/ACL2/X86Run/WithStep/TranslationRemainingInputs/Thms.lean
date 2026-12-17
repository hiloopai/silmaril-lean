module

public import Silmaril.Logic.ACL2.X86Run.WithStep.TranslationRemainingInputs.Check
public import Silmaril.Logic.ACL2.X86Run.WithStep.TranslationKeyInputs.Thms
public import Silmaril.Logic.ACL2.X86Run.WithStep.ReadIp.Thms
public import Silmaril.Logic.ACL2.X86Run.WithStep.AddressModeDispatch.Thms

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.TranslationRemainingInputs

open Standard Object Status

theorem memberEqual_equation (key values : Object) :
    memberEqual key values = eval Source.memberEqualFormals Source.memberEqual (by decide)
      ![key, values] := by cases values <;> rfl

theorem ctr_equation (index state : Object) :
    ctr index state = eval Source.ctrFormals Source.ctr (by decide) ![index, state] := rfl

theorem ctrA_equation (index state : Object) :
    ctr index state = eval Source.ctrAFormals Source.ctrA (by decide) ![index, state] := rfl

theorem supervisor_equation (state : Object) :
    supervisor state = eval Source.supervisorFormals Source.supervisor (by decide) (fun _ => state) := rfl

theorem supervisorA_equation (state : Object) :
    supervisor state = eval Source.supervisorAFormals Source.supervisorA (by decide) (fun _ => state) := rfl

theorem ctr_of_rejected (index state : Object) (h : recordP AppView.primitives state = false) :
    ctr index state = integer 0 :=
  AppView.persistentRead_of_not_recordP ctrField index state h

theorem supervisor_of_rejected (state : Object) (h : recordP AppView.primitives state = false) :
    supervisor state = nil :=
  AppView.persistentRead_of_not_recordP supervisorField nil state h

theorem n22_equation (value : Object) :
    n22 value = eval Source.n22Formals Source.n22 (by decide) (fun _ => value) := rfl

theorem cr0Fix_equation (value : Object) :
    ReadIp.n32 value = eval Source.cr0FixFormals Source.cr0Fix (by decide) (fun _ => value) := rfl

theorem cr4Fix_equation (value : Object) :
    loghead (integer 26) value = eval Source.cr4FixFormals Source.cr4Fix (by decide) (fun _ => value) := rfl

theorem wpBit_equation (value : Object) :
    wpBit value = eval Source.wpBitFormals Source.wpBit (by decide) (fun _ => value) := rfl

theorem smepBit_equation (value : Object) :
    smepBit value = eval Source.smepBitFormals Source.smepBit (by decide) (fun _ => value) := rfl

theorem smapBit_equation (value : Object) :
    smapBit value = eval Source.smapBitFormals Source.smapBit (by decide) (fun _ => value) := rfl

theorem selectorFix_equation (value : Object) :
    loghead (integer 16) value = eval Source.selectorFixFormals Source.selectorFix (by decide)
      (fun _ => value) := rfl

theorem rpl_equation (value : Object) :
    rpl value = eval Source.rplFormals Source.rpl (by decide) (fun _ => value) := rfl

theorem access_equation (value : Object) :
    accessFix value = eval Source.accessFormals Source.access (by decide) (fun _ => value) := rfl

theorem cpl_equation (supervisorValue state : Object) :
    selectedCpl supervisorValue state = eval Source.cplFormals Source.cpl (by decide)
      ![supervisorValue, state] := rfl

theorem supervisorBit_equation (value : Object) :
    supervisorBit value = eval Source.supervisorBitFormals Source.supervisorBit
      (by decide) (fun _ => value) := rfl

attribute [local irreducible] ctr supervisor AddressModeDispatch.visible TranslationKeyInputs.eval

/-- Feed all six remaining source-local inputs into the checked address/flags and lookup equation. -/
theorem select_equation (linear access state miss : Object) :
    selectResult linear access state miss = eval Source.selectFormals Source.select (by decide)
      ![linear, access, state, miss] := by
  rw [selectResult, TranslationKeyInputs.select_equation]
  rfl

end Silmaril.Logic.ACL2.X86Run.WithStep.TranslationRemainingInputs
