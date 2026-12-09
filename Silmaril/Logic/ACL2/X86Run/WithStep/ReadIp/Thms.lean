module

public import Silmaril.Logic.ACL2.X86Run.WithStep.ReadIp.Check
public import Silmaril.Logic.ACL2.X86Run.Status.Rip.Thms
public import Silmaril.Logic.ACL2.X86Run.WithStep.AddressSize.Thms
import Silmaril.Logic.ACL2.Standard.Objects.Thms
import Silmaril.Logic.ACL2.Standard.IntegerBits.Thms

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.ReadIp

open Standard Object Status

theorem n16_equation (value : Object) :
    n16 value = eval Source.n16Formals Source.n16 (by decide) (fun _ => value) := rfl

theorem n32_equation (value : Object) :
    n32 value = eval Source.n32Formals Source.n32 (by decide) (fun _ => value) := rfl

theorem n16_mod (value : Object) : n16 value = integer (value.integerFix % 65536) := rfl

theorem n32_mod (value : Object) : n32 value = integer (value.integerFix % 4294967296) := rfl

theorem read_equation (mode state : Object) :
    read mode state = eval Source.readFormals Source.read (by decide) ![mode, state] := rfl

theorem read_cases (mode state : Object) :
    read mode state =
      if mode = integer 0 then Rip.read state
      else if mode = integer 1 then
        if AddressSize.descriptorD (AddressSize.segmentAttribute (integer 1) state) = integer 1
        then n32 (Rip.read state) else n16 (Rip.read state)
      else integer 0 := by
  by_cases m64 : mode = integer 0 <;> by_cases mCompat : mode = integer 1 <;>
    by_cases d : AddressSize.descriptorD (AddressSize.segmentAttribute (integer 1) state) = integer 1 <;>
    simp [read, eql, Object.equal, ofBool, m64, mCompat, d]

theorem read_of_rejected (mode state : Object) (h : recordP AppView.primitives state = false) :
    read mode state = integer 0 := by
  rw [read_cases, Rip.read_of_rejected state h]
  simp [n16_mod, n32_mod]

end Silmaril.Logic.ACL2.X86Run.WithStep.ReadIp
