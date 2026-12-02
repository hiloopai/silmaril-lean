module

public import Silmaril.Logic.ACL2.X86Run.Status.FaultClassification.Check
import Silmaril.Proofs.Logic.ACL2.X86Run.Status.FaultClassification

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.FaultClassification

open Standard Object WithStep

theorem trueList_equation (value : Object) :
    ofBool value.trueListp = eval Source.trueListFormals Source.trueList (by decide)
      (fun _ => value) :=
  Proofs.Logic.ACL2.X86Run.Status.FaultClassification.trueList_equation value

theorem len_equation (value : Object) :
    value.len = eval Source.lenFormals Source.len (by decide) (fun _ => value) :=
  Proofs.Logic.ACL2.X86Run.Status.FaultClassification.len_equation value

theorem integerRange_equation (lo hi value : Object) :
    AddIp.integerRange lo hi value =
      eval Source.integerRangeFormals Source.integerRange (by decide) ![lo, hi, value] := rfl

theorem unsigned8_equation (value : Object) :
    ofBool (unsignedByteP 8 value) =
      eval Source.unsignedByteFormals Source.unsignedByte (by decide) ![integer 8, value] :=
  Proofs.Logic.ACL2.X86Run.Status.FaultClassification.unsigned8_equation value

theorem unsigned64_equation (value : Object) :
    ofBool (unsignedByteP 64 value) =
      eval Source.unsignedByteFormals Source.unsignedByte (by decide) ![integer 64, value] :=
  Proofs.Logic.ACL2.X86Run.Status.FaultClassification.unsigned64_equation value

theorem signed48_equation (value : Object) :
    ofBool (Environment.signedByteP 48 value) =
      AddIp.eval Source.signedByteFormals Source.signedByte (by decide) ![integer 48, value] :=
  Proofs.Logic.ACL2.X86Run.Status.FaultClassification.signed48_equation value

theorem page_equation (value : Object) :
    ofBool (page value) = eval Source.pageFormals Source.page (by decide) (fun _ => value) :=
  Proofs.Logic.ACL2.X86Run.Status.FaultClassification.page_equation value

theorem interrupt_equation (value : Object) :
    ofBool (interrupt value) = eval Source.interruptFormals Source.interrupt (by decide)
      (fun _ => value) :=
  Proofs.Logic.ACL2.X86Run.Status.FaultClassification.interrupt_equation value

end Silmaril.Logic.ACL2.X86Run.Status.FaultClassification
