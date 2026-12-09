module

public import Silmaril.Logic.ACL2.X86Run.Status.Rip.Check
public import Silmaril.Logic.ACL2.X86Run.Status.AppView.Thms
import Silmaril.Logic.ACL2.Standard.Objects.Thms

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.Rip

open Standard Object

theorem read_equation (state : Object) :
    read state = eval Source.readFormals Source.read (by decide) (fun _ => state) := rfl

theorem readA_equation (state : Object) :
    read state = eval Source.readAFormals Source.readA (by decide) (fun _ => state) := rfl

theorem read_of_rejected (state : Object) (h : recordP AppView.primitives state = false) :
    read state = integer 0 :=
  AppView.persistentRead_of_not_recordP field .nil state h

/-- The native signed-byte predicate requires an integer in the half-open signed interval. -/
theorem accepts_iff (value : Object) :
    (fieldRule fieldRules field).fieldType.accepts Tlb.recordFields value = true ↔
      ∃ n : Int, value = integer n ∧ -(2 ^ 47) ≤ n ∧ n < 2 ^ 47 := by
  change Environment.signedByteP 48 value = true ↔ _
  simp [Environment.signedByteP_iff]

theorem ifix_equation (value : Object) :
    value.ifix = eval Source.ifixFormals Source.ifix (by decide) (fun _ => value) := by
  change value.ifix = if ofBool value.integerp = .nil then integer 0 else value
  cases h : value.integerValue? with
  | none => simp [Object.ifix, Object.integerp, h, ofBool]
  | some n =>
    rw [(integerValue?_eq_some_iff value n).mp h]
    rfl

theorem logapp_equation (width low high : Object) :
    logapp width low high = eval Source.logappFormals Source.logapp (by decide) ![width, low, high] := rfl

theorem logext_equation (width value : Object) :
    logext width value = eval Source.logextFormals Source.logext (by decide) ![width, value] := rfl

theorem fix_equation (value : Object) :
    fix value = eval Source.fixFormals Source.fixCase (by decide) (fun _ => value) := rfl

theorem fix_of_noninteger (value : Object) (h : value.integerValue? = none) :
    fix value = integer 0 := by
  have fixed : value.ifix = integer 0 := by simp [Object.ifix, h]
  rw [fix, fixed]
  decide +kernel

end Silmaril.Logic.ACL2.X86Run.Status.Rip
