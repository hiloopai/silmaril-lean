module

public import Silmaril.Logic.ACL2.X86Run.Status.AppView.Check
import Silmaril.Proofs.Logic.ACL2.X86Run.Status.AppView

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.AppView

open Standard

theorem appView_identity : appViewName = Source.appViewName := rfl

/-- The structurally recursive interpretations satisfy the exact checked bodies
on every standard object, including malformed records and dotted lists. -/
theorem appView_equation (x : Object) :
    appView x = eval Source.appViewFormals Source.appView (by decide) (fun _ => x) :=
  Proofs.Logic.ACL2.X86Run.Status.AppView.appView_equation x

theorem appViewA_equation (x : Object) :
    appView x = eval Source.appViewAFormals Source.appViewA (by decide) (fun _ => x) :=
  Proofs.Logic.ACL2.X86Run.Status.AppView.appViewA_equation x

theorem xr_equation (field index x : Object) :
    persistentRead field index x = eval Source.xrFormals Source.xr (by decide) ![field, index, x] :=
  Proofs.Logic.ACL2.X86Run.Status.AppView.xr_equation field index x

/-- Record repair gives an empty entry spine when X86REC-P rejects the object. -/
theorem persistentRead_of_not_recordP (field index state : Object)
    (h : recordP primitives state = false) :
    persistentRead field index state = elemDefault field := by
  change get1 (.cons field index) (toRecord primitives state).car = elemDefault field
  simp [toRecord, h, get1, readEntries, Object.car, Object.nil]

theorem get_equation (key x : Object) :
    get1 key (toRecord primitives x).car = eval Source.getFormals Source.get (by decide) ![key, x] :=
  Proofs.Logic.ACL2.X86Run.Status.AppView.get_equation key x

theorem toMtr_equation (x : Object) :
    toRecord primitives x = eval Source.toMtrFormals Source.toMtr (by decide) (fun _ => x) :=
  Proofs.Logic.ACL2.X86Run.Status.AppView.toMtr_equation x

theorem get1_equation (key entries : Object) :
    get1 key entries = eval Source.get1Formals Source.get1 (by decide) ![key, entries] :=
  Proofs.Logic.ACL2.X86Run.Status.AppView.get1_equation key entries

theorem recP_equation (x : Object) :
    Object.ofBool (recordP primitives x) =
      eval Source.recPFormals Source.recP (by decide) (fun _ => x) :=
  Proofs.Logic.ACL2.X86Run.Status.AppView.recP_equation x

theorem recP1_equation (x : Object) :
    Object.ofBool (entriesP fieldRules Tlb.recordFields x) =
      eval Source.recP1Formals Source.recP1 (by decide) (fun _ => x) :=
  Proofs.Logic.ACL2.X86Run.Status.AppView.recP1_equation x

/-- The generated default dispatch has the exact EQL case semantics, including its NIL fallback. -/
theorem elemDefault_equation (key : Object) :
    elemDefault key = fieldRules.foldr
      (fun rule tail => if key.eql rule.name = .nil then tail else rule.fallback) .nil :=
  Proofs.Logic.ACL2.X86Run.Status.AppView.elemDefault_equation key

/-- The generated predicate dispatch returns T for any unlisted field. -/
theorem elemP_equation (key value : Object) :
    elemP key value = fieldRules.foldr
      (fun rule tail => if key.eql rule.name = .nil then tail
        else Object.ofBool (rule.fieldType.accepts Tlb.recordFields value)) .truth :=
  Proofs.Logic.ACL2.X86Run.Status.AppView.elemP_equation key value

theorem elemDefaultTop_equation (key : Object) :
    elemDefault key.car = eval Source.elemDefaultTopFormals Source.elemDefaultTop (by decide) (fun _ => key) :=
  Proofs.Logic.ACL2.X86Run.Status.AppView.elemDefaultTop_equation key

theorem elemPTop_equation (key value : Object) :
    elemP key.car value = eval Source.elemPTopFormals Source.elemPTop (by decide) ![key, value] :=
  Proofs.Logic.ACL2.X86Run.Status.AppView.elemPTop_equation key value

theorem boolFix_equation (value : Object) :
    Object.ofBool (decide (value ≠ .nil)) =
      eval Source.boolFixFormals Source.boolFix (by decide) (fun _ => value) :=
  Proofs.Logic.ACL2.X86Run.Status.AppView.boolFix_equation value

theorem ttyBufferP_equation (x : Object) :
    Object.ofBool (ttyBufferP x) = eval Source.ttyBufferPFormals Source.ttyBufferP
      (by decide) (fun _ => x) :=
  Proofs.Logic.ACL2.X86Run.Status.AppView.ttyBufferP_equation x

theorem endp_equation (x : Object) :
    Object.ofBool (!x.consp) = eval Source.endpFormals Source.endp (by decide) (fun _ => x) :=
  Proofs.Logic.ACL2.X86Run.Status.AppView.endp_equation x

theorem before_equation (x y : Object) :
    Object.ofBool (ObjectOrder.before x y) = eval Source.beforeFormals Source.before (by decide) ![x, y] :=
  Proofs.Logic.ACL2.X86Run.Status.AppView.before_equation x y

end Silmaril.Logic.ACL2.X86Run.Status.AppView
