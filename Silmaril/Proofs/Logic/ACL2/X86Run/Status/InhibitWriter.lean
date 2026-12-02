module

public import Silmaril.Logic.ACL2.X86Run.Status.InhibitWriter.Check

@[expose] public section

namespace Silmaril.Proofs.Logic.ACL2.X86Run.Status.InhibitWriter

open Silmaril.Logic.ACL2.Standard
open Silmaril.Logic.ACL2.X86Run.Status
open Silmaril.Logic.ACL2.X86Run.Status.InhibitWriter

theorem setRecord_equation (fix : Object → Object → Object) (key value state : Object) :
    setWith fix key value state =
      eval fix Source.setRecordFormals Source.setRecord (by rfl) ![key, value, state] := by
  unfold setWith setRecord
  rfl

end Silmaril.Proofs.Logic.ACL2.X86Run.Status.InhibitWriter
