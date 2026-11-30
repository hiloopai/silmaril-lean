module

public import Silmaril.Logic.ACL2.X86Schema.AppView.Defs
public import Silmaril.Logic.ACL2.X86Schema.Thms
import Silmaril.Proofs.Logic.ACL2.X86Schema.AppView

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Schema.AppView

open Standard Object X86Run.Status

/-- The persistent reader returns T exactly when the accepted entries omit the scalar key. -/
theorem read_projected (persistent : Object) : read persistent = ofBool (projectedBit persistent) :=
  Proofs.Logic.ACL2.X86Schema.AppView.read_projected persistent

theorem read_boolean (persistent : Object) : (X86Schema.Source.appViewSlot.accepts (read persistent)) = true := by
  rw [read_projected]
  cases projectedBit persistent <;> decide

/-- The representation relation is exactly as strong as the selected CORR clause. -/
theorem related_iff (foundation persistent : Object) :
    Related foundation persistent ↔ X86Schema.Source.appViewRead foundation = read persistent :=
  Proofs.Logic.ACL2.X86Schema.AppView.related_iff foundation persistent

/-- APP-VIEW's correspondence conclusion from the sparse and positional projections. -/
theorem read_agrees {foundation persistent : Object} (h : Related foundation persistent) :
    X86Schema.Source.appViewRead foundation = read persistent :=
  (related_iff foundation persistent).mp h

theorem create_recognized :
    logicalStateP (recordPrimitives fieldRules Tlb.recordFields) Source.create = true := rfl

/-- The field-local part of creator correspondence, with the declared Boolean initializer. -/
theorem related_create (foundation : Object) :
    Related foundation Source.create ↔
      foundation.readAt X86Schema.Source.appViewPosition = X86Schema.Source.appViewSlot.initialObject := Iff.rfl

theorem boolFix_guarded (value : Bool) : Source.boolFix (ofBool value) = ofBool value := by
  cases value <;> decide

/-- The projected writer obligation asks exactly for the installed bit in the persistent result. -/
theorem related_after_write (foundation persistentResult : Object) (value : Bool) :
    Related (X86Schema.Source.appViewWrite (ofBool value) foundation) persistentResult ↔
      projectedBit persistentResult = value := by
  rw [related_iff, X86Schema.appView_read_write, read_projected]
  cases value <;> cases projectedBit persistentResult <;> decide

end Silmaril.Logic.ACL2.X86Schema.AppView
