module

-- The Core dynamics reads source locations through `libraryLocation`, which splits the file name
-- with `String.splitOn`, and the array initializer sorts its elements with `List.mergeSort`;
-- these imports expose the bodies so that `cbv` can run the Core.
import all Init.Data.String.Legacy
import all Init.Data.String.Defs
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.List.Sort.Basic
public import Silmaril.Elf.Corpus.SqliteGlobalVersion.Context.Defs
public import Silmaril.Project.CompilesTo.Thms
public import Silmaril.Proofs.Elf.Corpus.SqliteBuildQueries.Context.Run

/-! # The Core runs of `sqlite3_libversion`

`Initialization.prepare` runs the actual global initializer with `run`, the
default stepper, and enters the getter in the resulting memory. When every
state of a run has exactly one successor, `run` takes it (`run_of_forced`), so
the forced runs that `cbv` evaluates decide `prepare` and the getter's run. One
`cbv` evaluation covers every caller payload: the initializer and the getter
never inspect the unrelated bytes.
-/

public section

namespace Silmaril.Proofs.Elf.Corpus.SqliteGlobalVersion.Context

open Silmaril.Project.CompilesTo (forcedRun forcedRun_sound safe_of_forced)
open Silmaril.Proofs.Elf.Corpus.SqliteBuildQueries.Context (forcedSteps forcedSteps_reaches)
open Silmaril.Elf.Corpus.SqliteGlobalVersion
open Silmaril.Cerberus Silmaril.Cerberus.Core Silmaril.Cerberus.Core.Dynamics

/-- With exactly one successor, the default stepper takes it. -/
theorem stepWith_of_successors {file : Program} {labels : Labels} {s t : State} {a : Label}
    (h : successors file labels s = [(a, t)]) :
    ∃ tr, stepWith 0 file labels s = .step tr ∧ tr.after = t := by
  cases hs : stepWith 0 file labels s with
  | step tr =>
    have hm := (successors_correct file labels s tr.action tr.after).mpr tr.valid
    rw [h] at hm
    simp only [List.mem_singleton, Prod.mk.injEq] at hm
    exact ⟨tr, rfl, hm.2⟩
  | ended o hc =>
    simp [successors, hc] at h

/-- A halted state has no successor. -/
theorem stepWith_of_halt {file : Program} {labels : Labels} {s : State} {o : Outcome}
    (hc : s.control = .halt o) : ∀ tr, stepWith 0 file labels s ≠ .step tr := by
  intro tr hs
  have hm := (successors_correct file labels s tr.action tr.after).mpr tr.valid
  simp [successors, hc] at hm

/-- **A forced run is the default run**: when each state up to a halt has one
successor, `run` ends at the same state with its outcome. -/
theorem run_of_forced {file : Program} {labels : Labels} :
    ∀ (n : Nat) (s h : State), forcedRun file labels n s = some h →
      (run file labels n s).finalState = h ∧
        ∃ o, h.control = .halt o ∧ (run file labels n s).ending = some o
  | 0, s, h, hr => by simp [forcedRun] at hr
  | n + 1, s, h, hr => by
    unfold forcedRun at hr
    split at hr
    · rename_i o hc
      cases hr
      cases hs : stepWith 0 file labels s with
      | step tr => exact absurd hs (stepWith_of_halt hc tr)
      | ended o' hc' =>
        refine ⟨?_, o', hc', ?_⟩ <;> simp [run, runWith, hs]
    · split at hr
      · rename_i a t hsucc
        obtain ⟨tr, hs, hafter⟩ := stepWith_of_successors hsucc
        subst hafter
        obtain ⟨hfin, o, hc, hend⟩ := run_of_forced n tr.after h hr
        refine ⟨?_, o, hc, ?_⟩
        · simp only [run, runWith, hs]
          exact hfin
        · simp only [run, runWith, hs]
          exact hend
      · cases hr

/-- The actual global, its type, its initializer and the getter body. -/
abbrev actual := Source.Elaboration.actual.get Source.Elaboration.actual_exists

/-- The initializer's entry, as `Initialization.prepare` builds it. -/
@[expose] def initEntry (p : Initialization.Payload) : State :=
  ⟨.effectExpr actual.2.2.1 ∅, [], Initialization.initialMemory p⟩

/-- The getter's entry in the initialized memory, as `Initialization.prepare` builds it. -/
@[expose] def getterEntry (memory : Mem.Concrete.State) : State :=
  ⟨.effectExpr actual.2.2.2
      (extendEnv [(actual.1, .object (.pointer (.allocated 1 (globalAddress : Int))))] ∅),
    [.procedureReturn (CallReach.bodyLabels actual.2.2.2)], memory⟩

/-- A run that ends at a defined outcome. -/
@[expose] def endsDefined : Option State → Bool
  | some h => match h.control with
    | .halt (.defined _) => true
    | _ => false
  | none => false

/-- The `a :: b :: xs` case of `List.mergeSort`, for `cbv`. -/
theorem mergeSort_cons_cons {α : Type} (a b : α) (xs : List α) (le : α → α → Bool) :
    (a :: b :: xs).mergeSort le =
      List.merge ((List.splitAt ((xs.length + 2 + 1) / 2) (a :: b :: xs)).1.mergeSort le)
        ((List.splitAt ((xs.length + 2 + 1) / 2) (a :: b :: xs)).2.mergeSort le) le := by
  rw [List.mergeSort.eq_def]
  rfl

attribute [local cbv_eval] Silmaril.Cerberus.Core.Dynamics.requestAux.eq_def
attribute [local cbv_eval] Silmaril.Cerberus.Core.Dynamics.hasCCall.eq_def
attribute [local cbv_eval] Silmaril.Cerberus.Core.Dynamics.controlHasCCall.eq_def
attribute [local cbv_eval] Silmaril.Cerberus.Core.Dynamics.activeCall.eq_def
attribute [local cbv_eval] Silmaril.Cerberus.Elaboration.Expressions.expression.eq_def
attribute [local cbv_eval] List.mergeSort_pair List.mergeSort_nil List.mergeSort_singleton
attribute [local cbv_eval] mergeSort_cons_cons

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
set_option cbv.maxSteps 16000000 in
/-- **The runs for every caller payload**: the initializer halts with the
pointer to object 1 at `globalAddress`; from the getter's entry in its memory,
the forced run ends normally, and after 29 steps the getter has that pointer
as its value, only the procedure frame is left, and the memory is unchanged
but for the current source location. -/
theorem runs (p : Initialization.Payload) :
    match forcedRun Source.Elaboration.core.toFile ∅ 2000 (initEntry p) with
    | some h =>
      h.control = .halt (.defined (.object (.pointer (.allocated 1 (globalAddress : Int))))) ∧
      endsDefined (forcedRun Source.Elaboration.function.file Source.Elaboration.function.labels
        400 (getterEntry h.memory)) = true ∧
      match forcedSteps Source.Elaboration.function.file Source.Elaboration.function.labels 29
          (getterEntry h.memory) with
      | some u =>
        u.control = .value (.loaded (.specified (.pointer (.allocated 1 (globalAddress : Int))))) ∧
        u.stack = [.procedureReturn Source.Elaboration.function.bodyLabels] ∧
        Context.memoryUnchanged h.memory u.memory
      | none => False
    | none => False := by
  -- `cbv` leaves the two value equations equal up to the integer literal's form.
  cbv
  exact ⟨rfl, rfl, trivial⟩

end Silmaril.Proofs.Elf.Corpus.SqliteGlobalVersion.Context
