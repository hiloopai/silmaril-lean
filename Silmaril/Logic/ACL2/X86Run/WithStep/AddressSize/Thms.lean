module

public import Silmaril.Logic.ACL2.X86Run.WithStep.AddressSize.Check
public import Silmaril.Logic.ACL2.X86Run.Status.AppView.Thms
import Silmaril.Logic.ACL2.Standard.FixedWidth.Thms
import Silmaril.Logic.ACL2.Standard.Objects.Thms

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.AddressSize

open Standard Object Status

theorem segmentAttribute_equation (index state : Object) :
    segmentAttribute index state =
      eval Source.segmentAttributeFormals Source.segmentAttribute (by decide) ![index, state] := rfl

theorem segmentAttributeA_equation (index state : Object) :
    segmentAttribute index state =
      eval Source.segmentAttributeAFormals Source.segmentAttributeA (by decide) ![index, state] := rfl

theorem segmentAttribute_of_rejected (index state : Object) (h : recordP AppView.primitives state = false) :
    segmentAttribute index state = integer 0 :=
  AppView.persistentRead_of_not_recordP segmentAttributeKey index state h

theorem descriptorD_equation (x : Object) :
    descriptorD x = eval Source.descriptorDFormals Source.descriptorD (by decide) (fun _ => x) := rfl

theorem descriptorFix_equation (x : Object) :
    loghead (integer 16) x = eval Source.descriptorFixFormals Source.descriptorFix
      (by decide) (fun _ => x) := rfl

theorem descriptorD_of_noninteger (x : Object) (h : x.integerValue? = none) :
    descriptorD x = integer 0 := fixedWidthProjection_of_noninteger h 16 1 10

theorem numericEqual_equation (x y : Object) :
    x.equal y = eval Source.numericEqualFormals Source.numericEqual (by decide) ![x, y] := rfl

theorem select_equation (mode override state : Object) :
    select mode override state = eval Source.selectFormals Source.select (by decide) ![mode, override, state] := rfl

theorem select_cases (mode override state : Object) :
    select mode override state =
      if mode = integer 0 then (if override = nil then integer 8 else integer 4)
      else if descriptorD (segmentAttribute (integer 1) state) = integer 1 then
        (if override = nil then integer 4 else integer 2)
      else (if override = nil then integer 2 else integer 4) := by
  by_cases m : mode = integer 0 <;> by_cases d : descriptorD (segmentAttribute (integer 1) state) = integer 1 <;>
    simp [select, Object.eql, Object.equal, ofBool, m, d]

theorem select_of_rejected (mode override state : Object) (h : recordP AppView.primitives state = false) :
    select mode override state =
      if mode = integer 0 then (if override = nil then integer 8 else integer 4)
      else (if override = nil then integer 2 else integer 4) := by
  rw [select_cases, segmentAttribute_of_rejected (integer 1) state h]
  have d : descriptorD (integer 0) ≠ integer 1 := by decide
  simp [d]

end Silmaril.Logic.ACL2.X86Run.WithStep.AddressSize
