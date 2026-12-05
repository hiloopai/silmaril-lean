module

public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent.MvEnv
public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent.FaultArm
public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent.Outer
import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Walk.Thms

@[expose] public section

/-!
The complete pinned PML4 parent body evaluated as #7398's `Pml4Walk.walk`, for every supplied
`Pml4Walk.Calls`.

This composes, without restating them, #7699's fault frame (`fault_enter`), #7725's fault arm
(`FaultArm.continuation_eval_of_fault`), #7715's frames (`MvEnv`) and the outer frame and
APP-VIEW split (`Outer.split_eval`). The entry-address, permission, PDPT, present, accessed and
set-accessed calls are the supplied `calls`; no external binding is closed.
-/

namespace Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent.BodyEval

open Standard Object Translated

variable (calls : Pml4Walk.Calls)

theorem faultTerm_eval_of_fault (env : Fin 16 → Object) (h : (integer 0).mvNth (env 0) ≠ nil) :
    (FaultEnv.faultTerm calls).eval (interpretation calls) env =
      Pml4Returns.faultReturn (Pml4Walk.returnCalls calls) (env 14) (env 13) (env 15) (env 0) := by
  have := FaultArm.continuation_eval_of_fault calls
    ((fault calls).enter (interpretation calls) env) (env 0) h rfl rfl
  rw [FaultEnv.fault_enter] at this
  exact this

theorem mvTerm_eval_of_fault (env : Fin 16 → Object)
    (h : (integer 0).mvNth (FaultEnv.permissionCall calls env) ≠ nil) :
    (FaultEnv.mvTerm calls).eval (interpretation calls) env =
      Pml4Returns.faultReturn (Pml4Walk.returnCalls calls) (env 14) (env 1) (env 0)
        (FaultEnv.permissionCall calls env) := by
  have := faultTerm_eval_of_fault calls ((mv calls).enter (interpretation calls) env) h
  rw [FaultEnv.mv_enter] at this
  exact this

theorem continuation_of_fault (linear address entry marking state : Object) (ctrl : Pml4EntryFields.Control)
    (h : (integer 0).mvNth (Pml4EntryFields.permission calls.permission linear entry state ctrl) ≠ nil) :
    Pml4Walk.continuation calls linear address entry marking state ctrl =
      Pml4Returns.faultReturn (Pml4Walk.returnCalls calls) entry address marking
        (Pml4EntryFields.permission calls.permission linear entry state ctrl) := by
  unfold Pml4Walk.continuation Pml4EntryFields.advance
  exact ite_eq_right h

theorem entryTerm_eval (linear address entry state : Object) (ctrl : Pml4EntryFields.Control) :
    (MvEnv.entryTerm calls).eval (interpretation calls)
        ![entry, state, address, ctrl 7, ctrl 6, ctrl 5, ctrl 4, ctrl 3, ctrl 2, ctrl 1, ctrl 0, linear] =
      Pml4Walk.continuation calls linear address entry (Pml4Walk.markingView state) state ctrl := by
  by_cases h : (integer 0).mvNth (Pml4EntryFields.permission calls.permission linear entry state ctrl) = nil
  · exact MvEnv.entryTerm_eval_of_nil calls linear address entry state ctrl h
  · have := mvTerm_eval_of_fault calls
      ((marking calls).enter (interpretation calls) ((permissionExecute calls).enter (interpretation calls)
        ((permissionWrite calls).enter (interpretation calls) ((permissionUser calls).enter (interpretation calls)
          ![entry, state, address, ctrl 7, ctrl 6, ctrl 5, ctrl 4, ctrl 3, ctrl 2, ctrl 1, ctrl 0, linear]))))
    rw [MvEnv.mv_env, MvEnv.permissionCall_env] at this
    rw [continuation_of_fault calls linear address entry _ state ctrl h]
    exact this h

/-- On the APP-VIEW branch the frames occupy, they are #7398's walk for both fault arms. -/
theorem walk_eq_linearTerm (function linear base state : Object) (ctrl : Pml4EntryFields.Control)
    (view : (Status.appView state).logicalNot ≠ nil) :
    Pml4Walk.walk calls linear base state ctrl =
      (MvEnv.linearTerm calls).eval (interpretation calls)
        ![function, base, ctrl 7, ctrl 6, ctrl 5, ctrl 4, ctrl 3, ctrl 2, ctrl 1, ctrl 0, linear, state] := by
  rw [MvEnv.linearTerm_eval_frames]
  erw [MvEnv.linear_enter, MvEnv.base_enter, MvEnv.address_enter, MvEnv.entry_enter, entryTerm_eval,
    Pml4Walk.walk, Pml4Walk.prelude, ite_eq_right view]
  rfl

/-- A term is determined by its raw source: the lowering is a function. -/
theorem term_eq_of_raw {S : Signature} {scope : List Name} :
    ∀ {a b : Term S scope}, a.raw = b.raw → a = b
  | ⟨_, c, l⟩, ⟨_, c', l'⟩, rfl => by
    cases Option.some.inj (l.symm.trans l')
    rfl

/-- The pinned walking arm, lowered as a whole, is #7715's composed frames. -/
theorem walking_eq : Outer.walking calls = MvEnv.linearTerm calls := term_eq_of_raw rfl

/-- For every supplied `Calls`, the complete pinned parent body evaluates as #7398's walk. -/
theorem body_eval (linear base state : Object) (ctrl : Pml4EntryFields.Control) :
    (Outer.body calls).eval (interpretation calls)
        ![linear, base, ctrl 0, ctrl 1, ctrl 2, ctrl 3, ctrl 4, ctrl 5, ctrl 6, ctrl 7, state] =
      Pml4Walk.walk calls linear base state ctrl := by
  rw [Outer.body, walking_eq]
  exact Outer.split_eval calls _ _ linear base state ctrl
    (fun view => (walk_eq_linearTerm calls Outer.functionName linear base state ctrl view).symm)

end Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent.BodyEval
