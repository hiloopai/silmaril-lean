module

public import Silmaril.Logic.ACL2.X86Run.WithStep.OperationMode.Check
public import Silmaril.Logic.ACL2.X86Run.WithStep.AddressSize.Thms
import Silmaril.Logic.ACL2.Standard.Objects.Thms

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.OperationMode

open Standard Object Status

theorem msr_equation (index state : Object) :
    msr index state = eval Source.msrFormals Source.msr (by decide) ![index, state] := rfl

theorem msrA_equation (index state : Object) :
    msr index state = eval Source.msrAFormals Source.msrA (by decide) ![index, state] := rfl

theorem msr_of_rejected (index state : Object) (h : recordP AppView.primitives state = false) :
    msr index state = integer 0 :=
  AppView.persistentRead_of_not_recordP msrKey index state h

theorem n12_equation (value : Object) :
    n12 value = eval Source.n12Formals Source.n12 (by decide) (fun _ => value) := rfl

theorem descriptorL_equation (value : Object) :
    descriptorL value = eval Source.descriptorLFormals Source.descriptorL (by decide)
      (fun _ => value) := rfl

theorem eferFix_equation (value : Object) :
    n12 value = eval Source.eferFixFormals Source.eferFix (by decide) (fun _ => value) := rfl

theorem eferLma_equation (value : Object) :
    eferLma value = eval Source.eferLmaFormals Source.eferLma (by decide) (fun _ => value) := rfl

theorem mode64_equation (state : Object) :
    mode64 state = eval Source.mode64Formals Source.mode64 (by decide) (fun _ => state) := rfl

theorem mode_equation (state : Object) :
    mode state = eval Source.modeFormals Source.mode (by decide) (fun _ => state) := rfl

theorem mode_cases (state : Object) :
    mode state =
      if eferLma (n12 (msr (integer 0) state)) = integer 1 ∧
          descriptorL (AddressSize.segmentAttribute (integer 1) state) = integer 1
      then integer 0 else integer 1 := by
  by_cases lma : eferLma (n12 (msr (integer 0) state)) = integer 1 <;>
    by_cases l : descriptorL (AddressSize.segmentAttribute (integer 1) state) = integer 1 <;>
    simp [mode, mode64, Object.equal, ofBool, lma, l]

theorem mode_of_rejected (state : Object) (h : recordP AppView.primitives state = false) :
    mode state = integer 1 := by
  rw [mode_cases, msr_of_rejected (integer 0) state h]
  have inactive : eferLma (n12 (integer 0)) ≠ integer 1 := by decide
  simp [inactive]

end Silmaril.Logic.ACL2.X86Run.WithStep.OperationMode
