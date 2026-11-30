module

public import Silmaril.Compiler.C.Compact.Flow.Defs
import Silmaril.Compiler.C.Flow.Thms

public section
namespace Silmaril.Proofs.Compiler.C.CompactFlow

open Silmaril.Compiler.C Silmaril.Compiler.C.Compact Silmaril.Compiler.C.Flow

theorem run_toFlow (body : Silmaril.Compiler.C.Compact.Body) (slots : Array Int) :
    observeFlow (body.toFlow.run flowSemantics slots) = (body.run slots).map some := by
  induction body generalizing slots with
  | ret value =>
    simp only [Compact.Body.toFlow, Compact.Body.run, Flow.Body.run, Decls.run, Stmt.run, Step.pure,
      Step.bind, flowSemantics]
    cases value.eval (readSlot slots) <;> simp [observeFlow, Except.map]
  | bind init next ih =>
    simp only [Compact.Body.toFlow, Compact.Body.run, Flow.Body.run, Decls.run, Step.bind, flowSemantics]
    cases init.eval (readSlot slots) with
    | error failure => simp [Except.map, observeFlow, Bind.bind, Except.bind]
    | ok value =>
      simpa only [Flow.Body.run, Step.bind, flowSemantics, Except.map, Bind.bind, Except.bind] using
        ih (slots.push value)
  | branch test yes no ihYes ihNo =>
    simp only [Compact.Body.toFlow, Compact.Body.run, Flow.Body.run, Decls.run, Stmt.run,
      Step.bind, Step.pure, flowSemantics]
    cases test.eval (readSlot slots) with
    | error failure => simp [Except.map, observeFlow, Bind.bind, Except.bind]
    | ok value =>
      simp only [Except.map, Bind.bind, Except.bind]
      by_cases truth : (value != 0) = true
      · simp only [ite_eq_left truth, Flow.Body.toStmt_run]
        simpa only [Flow.Body.run, flowSemantics, Step.bind, Except.map] using ihYes slots
      · simp only [ite_eq_right truth, Flow.Body.toStmt_run]
        simpa only [Flow.Body.run, flowSemantics, Step.bind, Except.map] using ihNo slots

end Silmaril.Proofs.Compiler.C.CompactFlow
