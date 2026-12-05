module

public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent.FaultEnv
import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Walk.Thms

@[expose] public section

/-!
The pinned PML4 parent's frames from the normalized linear address through MARKING-VIEW?,
composed with the MV and fault frames and the post-fault continuation.

`mv_env` lists the sixteen slots the three permission-argument frames and the marking frame
produce from the RM-LOW-64 entry frame's output: the three entry fields, MARKING-VIEW and
twelve carried bindings. With a NIL permission flag, the pinned frames after the entry read
evaluate to the #7398 `Pml4Walk.continuation`, and the frames from the linear-address
normalization evaluate to the #7398 `Pml4Walk.walk` on the APP-VIEW branch they occupy.
The entry-address, permission and PDPT calls stay explicit `Pml4Walk.Calls` parameters.
-/

namespace Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent.MvEnv

open Standard Object Translated

variable (calls : Pml4Walk.Calls)

/-- The three permission-argument frames and the marking frame closed over the MV lambda. -/
def entryTerm : Term (signature calls) Source.permissionUserScope :=
  (permissionUser calls).close ((permissionWrite calls).close
    ((permissionExecute calls).close ((marking calls).close (FaultEnv.mvTerm calls))))

/-- The linear, base, entry-address and entry frames closed over `entryTerm`. -/
def linearTerm : Term (signature calls) Source.linearScope :=
  (linear calls).close ((base calls).close ((address calls).close ((entry calls).close (entryTerm calls))))

theorem entryTerm_source :
    (entryTerm calls).raw =
      .lambda Source.permissionUserFormals
        (.lambda Source.permissionWriteFormals
          (.lambda Source.permissionExecuteFormals
            (.lambda Source.markingFormals (FaultEnv.mvTerm calls).raw Source.markingActuals)
            Source.permissionExecuteActuals)
          Source.permissionWriteActuals)
        Source.permissionUserActuals := rfl

theorem linearTerm_source :
    (linearTerm calls).raw =
      .lambda Source.linearFormals
        (.lambda Source.baseFormals
          (.lambda Source.addressFormals
            (.lambda Source.entryFormals (entryTerm calls).raw Source.entryActuals)
            Source.addressActuals)
          Source.baseActuals)
        Source.linearActuals := rfl

/-! The entry frame's output, in `Source.entryFormals` order, is
`![ENTRY, X86, P-ENTRY-ADDR, CPL, R-W-X, IMPLICIT-SUPERVISOR-ACCESS, NXE, AC, SMAP, SMEP, WP, LIN-ADDR]`.
`ctrl` lists WP, SMEP, SMAP, AC, NXE, IMPLICIT-SUPERVISOR-ACCESS, R-W-X and CPL as in #7398. -/

/-- The MV frame's sixteen input slots, in `Source.mvScope` order: MARKING-VIEW of X86, the
three entry fields, and twelve carried bindings. -/
theorem mv_env (linear address entry state : Object) (ctrl : Pml4EntryFields.Control) :
    (marking calls).enter (interpretation calls) ((permissionExecute calls).enter (interpretation calls)
      ((permissionWrite calls).enter (interpretation calls) ((permissionUser calls).enter (interpretation calls)
        ![entry, state, address, ctrl 7, ctrl 6, ctrl 5, ctrl 4, ctrl 3, ctrl 2, ctrl 1, ctrl 0, linear]))) =
      ![Pml4Walk.markingView state, address, state, ctrl 7, ctrl 6, ctrl 5, ctrl 4, ctrl 3, ctrl 2,
        ctrl 1, ctrl 0, Pml4EntryFields.field 1 63 entry, Pml4EntryFields.field 1 1 entry,
        Pml4EntryFields.field 1 2 entry, entry, linear] := by
  rfl

/-- The MV frame's permission call is the #7398 permission projection. -/
theorem permissionCall_env (linear address entry state : Object) (ctrl : Pml4EntryFields.Control) :
    FaultEnv.permissionCall calls
        ![Pml4Walk.markingView state, address, state, ctrl 7, ctrl 6, ctrl 5, ctrl 4, ctrl 3, ctrl 2,
          ctrl 1, ctrl 0, Pml4EntryFields.field 1 63 entry, Pml4EntryFields.field 1 1 entry,
          Pml4EntryFields.field 1 2 entry, entry, linear] =
      Pml4EntryFields.permission calls.permission linear entry state ctrl := rfl

/-- With a NIL permission flag, the frames after the entry read are the #7398 continuation. -/
theorem entryTerm_eval_of_nil (linear address entry state : Object) (ctrl : Pml4EntryFields.Control)
    (h : (integer 0).mvNth (Pml4EntryFields.permission calls.permission linear entry state ctrl) = nil) :
    (entryTerm calls).eval (interpretation calls)
        ![entry, state, address, ctrl 7, ctrl 6, ctrl 5, ctrl 4, ctrl 3, ctrl 2, ctrl 1, ctrl 0, linear] =
      Pml4Walk.continuation calls linear address entry (Pml4Walk.markingView state) state ctrl := by
  have := FaultEnv.mvTerm_eval_of_nil calls
    ((marking calls).enter (interpretation calls) ((permissionExecute calls).enter (interpretation calls)
      ((permissionWrite calls).enter (interpretation calls) ((permissionUser calls).enter (interpretation calls)
        ![entry, state, address, ctrl 7, ctrl 6, ctrl 5, ctrl 4, ctrl 3, ctrl 2, ctrl 1, ctrl 0, linear]))))
  rw [mv_env, permissionCall_env] at this
  rw [Pml4Walk.continuation_of_nil calls linear address entry _ state ctrl h]
  exact this h

/-! The linear frame's input, in `Source.linearScope` order, is
`![__FUNCTION__, BASE-ADDR, CPL, R-W-X, IMPLICIT-SUPERVISOR-ACCESS, NXE, AC, SMAP, SMEP, WP, LIN-ADDR, X86]`. -/

/-- The linear frame normalizes LIN-ADDR. -/
theorem linear_enter (function linear base state : Object) (ctrl : Pml4EntryFields.Control) :
    (Pml4Parent.linear calls).enter (interpretation calls)
        ![function, base, ctrl 7, ctrl 6, ctrl 5, ctrl 4, ctrl 3, ctrl 2, ctrl 1, ctrl 0, linear, state] =
      ![TranslationKeyInputs.fixAddress linear, ctrl 0, ctrl 1, ctrl 2, ctrl 3, ctrl 4, ctrl 5, ctrl 6,
        ctrl 7, state, base] := by
  rfl

/-- The base frame clears the low twelve bits of BASE-ADDR truncated to 52 bits. -/
theorem base_enter (linear base state : Object) (ctrl : Pml4EntryFields.Control) :
    (Pml4Parent.base calls).enter (interpretation calls)
        ![linear, ctrl 0, ctrl 1, ctrl 2, ctrl 3, ctrl 4, ctrl 5, ctrl 6, ctrl 7, state, base] =
      ![partInstallWidthLow (integer 0) (loghead (integer 52) base) (integer 12) (integer 0), state,
        ctrl 7, ctrl 6, ctrl 5, ctrl 4, ctrl 3, ctrl 2, ctrl 1, ctrl 0, linear] := by
  rfl

/-- The address frame binds P-ENTRY-ADDR to the explicit entry-address call. -/
theorem address_enter (linear base state : Object) (ctrl : Pml4EntryFields.Control) :
    (address calls).enter (interpretation calls)
        ![base, state, ctrl 7, ctrl 6, ctrl 5, ctrl 4, ctrl 3, ctrl 2, ctrl 1, ctrl 0, linear] =
      ![calls.entryAddress linear base, linear, ctrl 0, ctrl 1, ctrl 2, ctrl 3, ctrl 4, ctrl 5, ctrl 6,
        ctrl 7, state] := by
  rfl

/-- The entry frame binds ENTRY to the RM-LOW-64 read of P-ENTRY-ADDR. -/
theorem entry_enter (linear address state : Object) (ctrl : Pml4EntryFields.Control) :
    (entry calls).enter (interpretation calls)
        ![address, linear, ctrl 0, ctrl 1, ctrl 2, ctrl 3, ctrl 4, ctrl 5, ctrl 6, ctrl 7, state] =
      ![PhysicalRead.read64 address state, state, address, ctrl 7, ctrl 6, ctrl 5, ctrl 4, ctrl 3,
        ctrl 2, ctrl 1, ctrl 0, linear] := by
  rfl

/-- The linear, base, address and entry frames enter in order. -/
theorem linearTerm_eval_frames (env : Fin 12 → Object) :
    (linearTerm calls).eval (interpretation calls) env =
      (entryTerm calls).eval (interpretation calls)
        ((entry calls).enter (interpretation calls) ((address calls).enter (interpretation calls)
          ((Pml4Parent.base calls).enter (interpretation calls)
            ((Pml4Parent.linear calls).enter (interpretation calls) env)))) := by
  rfl

/-- With a NIL permission flag, the frames from the linear-address normalization reach the
#7398 continuation on the normalized address, entry address and entry read. -/
theorem linearTerm_eval_of_nil (function linear base state : Object) (ctrl : Pml4EntryFields.Control)
    (h : (integer 0).mvNth (Pml4EntryFields.permission calls.permission (TranslationKeyInputs.fixAddress linear)
      (PhysicalRead.read64 (calls.entryAddress (TranslationKeyInputs.fixAddress linear)
        (partInstallWidthLow (integer 0) (loghead (integer 52) base) (integer 12) (integer 0))) state)
      state ctrl) = nil) :
    (linearTerm calls).eval (interpretation calls)
        ![function, base, ctrl 7, ctrl 6, ctrl 5, ctrl 4, ctrl 3, ctrl 2, ctrl 1, ctrl 0, linear, state] =
      Pml4Walk.continuation calls (TranslationKeyInputs.fixAddress linear)
        (calls.entryAddress (TranslationKeyInputs.fixAddress linear)
          (partInstallWidthLow (integer 0) (loghead (integer 52) base) (integer 12) (integer 0)))
        (PhysicalRead.read64 (calls.entryAddress (TranslationKeyInputs.fixAddress linear)
          (partInstallWidthLow (integer 0) (loghead (integer 52) base) (integer 12) (integer 0))) state)
        (Pml4Walk.markingView state) state ctrl := by
  rw [linearTerm_eval_frames]
  erw [linear_enter, base_enter, address_enter, entry_enter]
  exact entryTerm_eval_of_nil calls _ _ _ state ctrl h

/-- On the APP-VIEW branch the frames occupy, with a NIL permission flag, they evaluate to the
#7398 walk projection. -/
theorem walk_eq_linearTerm (function linear base state : Object) (ctrl : Pml4EntryFields.Control)
    (view : (Status.appView state).logicalNot ≠ nil)
    (h : (integer 0).mvNth (Pml4EntryFields.permission calls.permission (TranslationKeyInputs.fixAddress linear)
      (PhysicalRead.read64 (calls.entryAddress (TranslationKeyInputs.fixAddress linear)
        (partInstallWidthLow (integer 0) (loghead (integer 52) base) (integer 12) (integer 0))) state)
      state ctrl) = nil) :
    Pml4Walk.walk calls linear base state ctrl =
      (linearTerm calls).eval (interpretation calls)
        ![function, base, ctrl 7, ctrl 6, ctrl 5, ctrl 4, ctrl 3, ctrl 2, ctrl 1, ctrl 0, linear, state] := by
  rw [linearTerm_eval_of_nil calls function linear base state ctrl h, Pml4Walk.walk, Pml4Walk.prelude,
    ite_eq_right view]
  rfl

end Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent.MvEnv
