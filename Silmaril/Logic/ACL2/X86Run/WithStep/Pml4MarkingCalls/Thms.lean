module

public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4MarkingCalls.Defs
public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Marking.Check
public import Silmaril.Logic.ACL2.X86Run.Status.PeripheralWrite.Check
import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Marking.Thms

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.Pml4MarkingCalls

open Standard Object Status

variable (entryAddress : Object → Object → Object) (permission : Pml4EntryFields.Call 15)
  (pdpt : Pml4EntryFields.Call 14)

/-- The supplied PAGE-PRESENT is the pinned PAGE-PRESENT source. -/
theorem present_source (entry : Object) :
    (calls entryAddress permission pdpt).present entry =
      Pml4Marking.eval Pml4Marking.Source.presentFormals Pml4Marking.Source.present (by rfl) ![entry] :=
  Pml4Marking.present_equation entry

/-- The supplied ACCESSED-BIT is the pinned ACCESSED-BIT source. -/
theorem accessed_source (entry : Object) :
    (calls entryAddress permission pdpt).accessed entry =
      Pml4Marking.eval Pml4Marking.Source.accessedFormals Pml4Marking.Source.accessed (by rfl) ![entry] :=
  Pml4Marking.accessed_equation entry

/-- The supplied SET-ACCESSED-BIT is the pinned SET-ACCESSED-BIT source. -/
theorem setAccessed_source (entry : Object) :
    (calls entryAddress permission pdpt).setAccessed entry =
      Pml4Marking.eval Pml4Marking.Source.setAccessedFormals Pml4Marking.Source.setAccessed (by rfl)
        ![entry] :=
  Pml4Marking.setAccessed_equation entry

/-- The marking write of the return projections is the pinned marking write binder. -/
theorem write_source (address entry state : Object) :
    (Pml4Walk.returnCalls (calls entryAddress permission pdpt)).write address
        ((Pml4Walk.returnCalls (calls entryAddress permission pdpt)).setAccessed entry) state =
      Pml4Marking.eval Pml4Marking.Source.writeFormals Pml4Marking.Source.write (by rfl)
        ![address, entry, state] :=
  Pml4Marking.write_equation address entry state

/-- The accessed-bit update of both return paths, through the pinned ACCESSED-BIT and marking
write sources. -/
theorem markAccessed_source (address entry state : Object) :
    Pml4Returns.markAccessed (Pml4Walk.returnCalls (calls entryAddress permission pdpt)) address entry state =
      if (Pml4Marking.eval Pml4Marking.Source.accessedFormals Pml4Marking.Source.accessed (by rfl)
          ![entry]).equal (integer 0) = nil then state
      else Pml4Marking.eval Pml4Marking.Source.writeFormals Pml4Marking.Source.write (by rfl)
        ![address, entry, state] := by
  rw [← Pml4Marking.accessed_equation, ← Pml4Marking.write_equation]
  rfl

/-- The marking write reaches the pinned WM-LOW-64 source on the pinned SET-ACCESSED-BIT. -/
theorem markAccessed_write64 (address entry state : Object)
    (h : (Pml4Marking.accessed entry).equal (integer 0) ≠ nil) :
    Pml4Returns.markAccessed (Pml4Walk.returnCalls (calls entryAddress permission pdpt)) address entry state =
      PeripheralWrite.eval PeripheralWrite.Source.write64Formals PeripheralWrite.Source.write64 (by decide)
        ![address, Pml4Marking.setAccessed entry, state] := by
  rw [← Pml4Marking.write_source_equation, ← Pml4Marking.write_equation]
  exact ite_eq_right h

/-- The fault return through the pinned PAGE-PRESENT source; the update is `markAccessed_source`. -/
theorem faultReturn_source (entry address marking result : Object) :
    Pml4Returns.faultReturn (Pml4Walk.returnCalls (calls entryAddress permission pdpt))
        entry address marking result =
      .ofList [Pml4Returns.pageFault, (integer 1).mvNth result,
        if (if marking = nil then nil
            else (Pml4Marking.eval Pml4Marking.Source.presentFormals Pml4Marking.Source.present (by rfl)
              ![entry]).equal (integer 1)) = nil then (integer 2).mvNth result
        else Pml4Returns.markAccessed (Pml4Walk.returnCalls (calls entryAddress permission pdpt))
          address entry ((integer 2).mvNth result)] := by
  rw [← Pml4Marking.present_equation]
  rfl

end Silmaril.Logic.ACL2.X86Run.WithStep.Pml4MarkingCalls
