module

import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent.Frames
import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent.Pdpt
import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent.FaultArm
import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent.Outer
import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent.FaultEnv
import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent.MvEnv
import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent.BodyEval
import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent.Structural

namespace Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent

open Standard Object Translated

example {S : Signature} {scope formals : List Name}
    (M : Interpretation S) (frame : Frame S scope formals)
    (body : Term S formals) (env : Fin scope.length → Object) :
    (frame.close body).eval M env = body.eval M (frame.enter M env) :=
  Frame.eval_close M frame body env

example {S : Signature} {scope : List Name}
    (M : Interpretation S) (test yes no : Term S scope)
    (env : Fin scope.length → Object) :
    (test.branch yes no).eval M env =
      if test.eval M env = .nil then no.eval M env else yes.eval M env :=
  Term.eval_branch M test yes no env

#print axioms Frame.eval_close
#print axioms Term.eval_branch

example (calls : Pml4Walk.Calls) : (Pdpt.continuation calls).raw = Pdpt.located.2 :=
  Pdpt.continuation_source calls

example (calls : Pml4Walk.Calls) (env : Fin 18 → Object) (h : env 0 = .nil) :
    (Pdpt.continuation calls).eval (interpretation calls) env =
      Pml4Returns.finish (Pml4Walk.returnCalls calls) (env 15) (env 17)
        (calls.pdpt ![env 3, Pml4EntryFields.tableBase (env 16), env 4, env 5, env 6, env 7, env 8,
          env 9, env 10, env 11, env 12, env 13, env 14, env 2]) :=
  Pdpt.continuation_eval_of_nil calls env h

#print axioms Pdpt.located_scope
#print axioms Pdpt.continuation_source
#print axioms Pdpt.finish_source
#print axioms Pdpt.continuation_eval
#print axioms Pdpt.nilFault_eval_frames
#print axioms Pdpt.pdptBase_enter
#print axioms Pdpt.pdpt_enter
#print axioms Pdpt.finish_eval
#print axioms Pdpt.nilFault_eval
#print axioms Pdpt.continuation_eval_of_nil
#print axioms FaultArm.fault_source
#print axioms FaultArm.bridge_source
#print axioms FaultArm.bridge_enter
#print axioms FaultArm.bridged_eval
#print axioms FaultArm.bridge_eval
#print axioms FaultArm.faultArm_eval_bridge
#print axioms FaultArm.faultArm_eval
#print axioms FaultArm.continuation_eval_of_fault
#print axioms Outer.split_source
#print axioms Outer.body_source
#print axioms Outer.outer_enter
#print axioms Outer.test_eval
#print axioms Outer.appViewReturn_eval
#print axioms Outer.split_eval

example (calls : Pml4Walk.Calls) :
    (FaultEnv.mvTerm calls).raw = .lambda Source.mvFormals
      (.lambda Source.faultFormals Source.remainder Source.faultActuals) Source.mvActuals :=
  FaultEnv.mvTerm_source calls

#print axioms FaultEnv.faultFormals_eq
#print axioms FaultEnv.remainder_source
#print axioms FaultEnv.faultTerm_source
#print axioms FaultEnv.mvTerm_source
#print axioms FaultEnv.fault_enter
#print axioms FaultEnv.faultTerm_eval_of_nil
#print axioms FaultEnv.mv_enter
#print axioms FaultEnv.mvTerm_eval_of_nil
#print axioms MvEnv.entryTerm_source
#print axioms MvEnv.linearTerm_source
#print axioms MvEnv.mv_env
#print axioms MvEnv.permissionCall_env
#print axioms MvEnv.entryTerm_eval_of_nil
#print axioms MvEnv.linear_enter
#print axioms MvEnv.base_enter
#print axioms MvEnv.address_enter
#print axioms MvEnv.entry_enter
#print axioms MvEnv.linearTerm_eval_frames
#print axioms MvEnv.linearTerm_eval_of_nil
#print axioms MvEnv.walk_eq_linearTerm

example (calls : Pml4Walk.Calls) (linear base state : Object) (ctrl : Pml4EntryFields.Control) :
    (Outer.body calls).raw = OuterSource.body ∧
      (Outer.body calls).eval (interpretation calls)
          ![linear, base, ctrl 0, ctrl 1, ctrl 2, ctrl 3, ctrl 4, ctrl 5, ctrl 6, ctrl 7, state] =
        Pml4Walk.walk calls linear base state ctrl :=
  ⟨Outer.body_source calls, BodyEval.body_eval calls linear base state ctrl⟩

#print axioms BodyEval.faultTerm_eval_of_fault
#print axioms BodyEval.mvTerm_eval_of_fault
#print axioms BodyEval.continuation_of_fault
#print axioms BodyEval.entryTerm_eval
#print axioms BodyEval.walk_eq_linearTerm
#print axioms BodyEval.term_eq_of_raw
#print axioms BodyEval.walking_eq
#print axioms BodyEval.body_eval

end Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent
