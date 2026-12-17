module

public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Walk.Check
import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4EntryAddress.Thms
import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Marking.Thms

public section

namespace Silmaril.Proofs.Logic.ACL2.X86Run.WithStep.Pml4Walk

open Silmaril.Logic.ACL2.X86Run.WithStep
open Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Walk

theorem logicalCalls_eq_sourceCalls (permission : Pml4EntryFields.Call 15)
    (pdpt : Pml4EntryFields.Call 14) : logicalCalls permission pdpt = sourceCalls permission pdpt := by
  have address := funext fun linear => funext fun base =>
    Pml4EntryAddress.address_equation PhysicalRead.read64 linear base
  have present := funext Pml4Marking.present_equation
  have accessed := funext Pml4Marking.accessed_equation
  have setAccessed := funext Pml4Marking.setAccessed_equation
  simp only [logicalCalls, sourceCalls, address, present, accessed, setAccessed]

end Silmaril.Proofs.Logic.ACL2.X86Run.WithStep.Pml4Walk
