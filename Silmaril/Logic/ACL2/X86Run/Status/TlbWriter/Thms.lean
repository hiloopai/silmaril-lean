module

public import Silmaril.Logic.ACL2.X86Run.Status.TlbWriter.Check
public import Silmaril.Logic.ACL2.X86Run.Status.InhibitWriter.Thms
import Silmaril.Logic.ACL2.Standard.Objects.Thms

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.TlbWriter

open Standard Object

theorem fix_equation (value : Object) :
    fix value = eval Source.fixFormals Source.fix (by decide) (fun _ => value) := by
  change fix value = if ofBool (Tlb.tlbP value) = nil then Tlb.layout.marker else value
  cases valid : Tlb.tlbP value <;> simp [fix, ofBool, valid]

theorem selectedFix_equation (value : Object) :
    selectedFix Tlb.layout.marker value =
      eval Source.fixCaseFormals Source.fixCase (by decide) (fun _ => value) := rfl

theorem writeA_equation (value state : Object) :
    write value state = eval Source.writeAFormals Source.writeA (by decide) ![value, state] := rfl

theorem write_equation (value state : Object) :
    write value state = eval Source.writeFormals Source.write (by decide) ![value, state] := rfl

theorem write_of_rejected_value (value state : Object) (h : Tlb.tlbP value = false) :
    write value state = write Tlb.layout.marker state := by
  have marker : fix Tlb.layout.marker = Tlb.layout.marker := by decide
  have fallback : fix value = Tlb.layout.marker := by simp [fix, h]
  unfold write
  rw [fallback, marker]

end Silmaril.Logic.ACL2.X86Run.Status.TlbWriter
