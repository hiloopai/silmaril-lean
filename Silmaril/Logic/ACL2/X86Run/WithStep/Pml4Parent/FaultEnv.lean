module

public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent.Frames
public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent.Pdpt

@[expose] public section

/-!
The pinned MV and fault-binder frames composed with the post-fault continuation.

`fault_enter` lists the eighteen slots the fault binder produces from its sixteen inputs:
MV-NTH 0, 1 and 2 of the permission result MV, then fifteen carried bindings. `mv_enter`
binds MV to the explicit PAGING-ENTRY-NO-PAGE-FAULT-P call. The fault arm stays the pinned
Raw subterm; the permission and PDPT calls stay explicit `Pml4Walk.Calls` parameters.
-/

namespace Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent.FaultEnv

open Standard Object Translated

variable (calls : Pml4Walk.Calls)

/-- The fault binder's formals are the continuation's scope. -/
theorem faultFormals_eq : Source.faultFormals = Pdpt.faultScope := rfl

/-- The generated remainder is the continuation reassembled in #7693. -/
theorem remainder_source :
    Pdpt.located = (Source.remainderScope, Source.remainder) ∧
      (Pdpt.continuation calls).raw = Source.remainder := ⟨rfl, rfl⟩

/-- The fault binder closed over the continuation: the pinned fault lambda. -/
def faultTerm : Term (signature calls) Source.faultScope := (fault calls).close (Pdpt.continuation calls)

/-- The MV frame closed over the fault binder: the pinned MV lambda. -/
def mvTerm : Term (signature calls) Source.mvScope := (mv calls).close (faultTerm calls)

theorem faultTerm_source :
    (faultTerm calls).raw = .lambda Source.faultFormals Source.remainder Source.faultActuals := rfl

theorem mvTerm_source :
    (mvTerm calls).raw = .lambda Source.mvFormals
      (.lambda Source.faultFormals Source.remainder Source.faultActuals) Source.mvActuals := rfl

/-! Slots of `Source.faultScope`: 0 MV, 1 LIN-ADDR, 2 U/S-ALL, 3 R/W-ALL, 4 X/D-ALL, 5 WP,
6 SMEP, 7 SMAP, 8 AC, 9 NXE, 10 IMPLICIT-SUPERVISOR-ACCESS, 11 R-W-X, 12 CPL,
13 P-ENTRY-ADDR, 14 ENTRY, 15 MARKING-VIEW?. -/

/-- The eighteen slots of the fault binder's output, in `Pdpt.faultScope` order. -/
theorem fault_enter (env : Fin 16 → Object) :
    (fault calls).enter (interpretation calls) env =
      ![(integer 0).mvNth (env 0), (integer 1).mvNth (env 0), (integer 2).mvNth (env 0),
        env 1, env 2, env 3, env 4, env 5, env 6, env 7, env 8, env 9, env 10, env 11, env 12,
        env 13, env 14, env 15] := by
  rfl

/-- A NIL MV-NTH 0 of the permission result takes the PDPT arm. -/
theorem faultTerm_eval_of_nil (env : Fin 16 → Object) (h : (integer 0).mvNth (env 0) = nil) :
    (faultTerm calls).eval (interpretation calls) env =
      Pml4Returns.finish (Pml4Walk.returnCalls calls) (env 13) (env 15)
        (calls.pdpt ![env 1, Pml4EntryFields.tableBase (env 14), env 2, env 3, env 4, env 5,
          env 6, env 7, env 8, env 9, env 10, env 11, env 12, (integer 2).mvNth (env 0)]) := by
  have := Pdpt.continuation_eval_of_nil calls ((fault calls).enter (interpretation calls) env) h
  rw [fault_enter] at this
  exact this

/-! Slots of `Source.mvScope`: 0 MARKING-VIEW?, 1 P-ENTRY-ADDR, 2 X86, 3 CPL, 4 R-W-X,
5 IMPLICIT-SUPERVISOR-ACCESS, 6 NXE, 7 AC, 8 SMAP, 9 SMEP, 10 WP, 11 X/D-ALL, 12 R/W-ALL,
13 U/S-ALL, 14 ENTRY, 15 LIN-ADDR. -/

/-- The explicit permission call on the MV frame's inputs, in source argument order. -/
def permissionCall (env : Fin 16 → Object) : Object :=
  calls.permission ![integer 3, env 15, env 14, env 13, env 12, env 11, env 10, env 9, env 8,
    env 7, env 6, env 5, env 4, env 3, env 2]

/-- MV handoff: MV is the explicit permission call; fifteen bindings are carried. -/
theorem mv_enter (env : Fin 16 → Object) :
    (mv calls).enter (interpretation calls) env =
      ![permissionCall calls env, env 15, env 13, env 12, env 11, env 10, env 9, env 8, env 7,
        env 6, env 5, env 4, env 3, env 1, env 14, env 0] := by
  rfl

/-- With a NIL permission flag, the MV and fault frames reach the PDPT finish projection. -/
theorem mvTerm_eval_of_nil (env : Fin 16 → Object)
    (h : (integer 0).mvNth (permissionCall calls env) = nil) :
    (mvTerm calls).eval (interpretation calls) env =
      Pml4Returns.finish (Pml4Walk.returnCalls calls) (env 1) (env 0)
        (calls.pdpt ![env 15, Pml4EntryFields.tableBase (env 14), env 13, env 12, env 11, env 10,
          env 9, env 8, env 7, env 6, env 5, env 4, env 3,
          (integer 2).mvNth (permissionCall calls env)]) := by
  have := faultTerm_eval_of_nil calls ((mv calls).enter (interpretation calls) env) h
  rw [mv_enter] at this
  exact this

end Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent.FaultEnv
