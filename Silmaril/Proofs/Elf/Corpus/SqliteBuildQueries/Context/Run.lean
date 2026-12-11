module

-- The Core dynamics reads source locations through `libraryLocation`, which splits the file name
-- with `String.splitOn`; these imports expose the String bodies so that `cbv` can run the Core.
import all Init.Data.String.Legacy
import all Init.Data.String.Defs
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
public import Silmaril.Elf.Corpus.SqliteBuildQueries.Context.Defs
public import Silmaril.Project.CompilesTo.Thms
public import Silmaril.Project.Shapes.CompilesTo.Translate.Defs

/-! # The Core runs of the build-query getters

From `Context.prepare`, each getter's Core run is forced: every state has one
successor. `cbv` runs it to `Defined(Specified n)`, and `safe_of_forced` makes
the entry safe. After 72 steps the run reaches a final state with the value
`n`. Its allocations, bytes, dead objects and output are the entry's, and only
the current source location has moved.
-/

namespace Silmaril.Proofs.Elf.Corpus.SqliteBuildQueries.Context

open Silmaril.Project.CompilesTo (forcedRun forcedRun_sound safe_of_forced)
open Silmaril.Project.Shapes.CompilesTo (endsInt)
open Silmaril.Elf.Corpus.SqliteBuildQueries
open Silmaril.Cerberus Silmaril.Cerberus.Core Silmaril.Cerberus.Core.Dynamics

attribute [local cbv_eval] Silmaril.Cerberus.Core.Dynamics.requestAux.eq_def
attribute [local cbv_eval] Silmaril.Cerberus.Core.Dynamics.hasCCall.eq_def
attribute [local cbv_eval] Silmaril.Cerberus.Core.Dynamics.controlHasCCall.eq_def
attribute [local cbv_eval] Silmaril.Cerberus.Core.Dynamics.activeCall.eq_def
attribute [local cbv_eval] Silmaril.Cerberus.Elaboration.Expressions.expression.eq_def
attribute [local cbv_eval] List.mergeSort_pair List.mergeSort_nil List.mergeSort_singleton

/-- The getter's constant: `SQLITE_VERSION_NUMBER` and `SQLITE_THREADSAFE`. -/
@[expose] public def result : Getter → Int
  | .versionNumber => 3054001
  | .threadsafe => 1

/-- The state after `n` forced steps: each state before it has exactly one successor. -/
@[expose] public def forcedSteps (file : Program) (labels : Labels) : Nat → State → Option State
  | 0, s => some s
  | n + 1, s =>
    match successors file labels s with
    | [(_, t)] => forcedSteps file labels n t
    | _ => none

/-- Forced steps are Core steps. -/
public theorem forcedSteps_reaches {file : Program} {labels : Labels} :
    ∀ (n : Nat) {s u : State}, forcedSteps file labels n s = some u →
      Relation.ReflTransGen (fun x y => ∃ a, Step file labels x a y) s u
  | 0, s, u, h => by
    cases h
    exact .refl
  | n + 1, s, u, h => by
    unfold forcedSteps at h
    split at h
    · rename_i a t hsucc
      have hstep : Step file labels s a t :=
        (successors_correct file labels s a t).mp (by rw [hsucc]; simp)
      exact .head ⟨a, hstep⟩ (forcedSteps_reaches n h)
    · cases h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
set_option cbv.maxSteps 16000000 in
/-- The forced Core run from the entry ends at `Defined(Specified n)`. -/
public theorem halts (g : Getter) :
    endsInt (result g) (forcedRun (Source.Elaboration.function g).file
      (Source.Elaboration.function g).labels 400 (Context.prepare g)) = true := by
  cases g <;> cbv

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
set_option cbv.maxSteps 16000000 in
public theorem final_isSome (g : Getter) :
    (forcedSteps (Source.Elaboration.function g).file (Source.Elaboration.function g).labels 72
      (Context.prepare g)).isSome = true := by
  cases g <;> cbv

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
set_option cbv.maxSteps 16000000 in
/-- After 72 steps the body has the value `n` and only the procedure frame is
left. The allocations, bytes, dead objects and output are the entry's; only the
current source location differs. -/
public theorem final (g : Getter) :
    let u := (forcedSteps (Source.Elaboration.function g).file
      (Source.Elaboration.function g).labels 72 (Context.prepare g)).get (final_isSome g)
    u.control = .value (.loaded (.specified (.integer (result g)))) ∧
      u.stack = [.procedureReturn (Source.Elaboration.function g).bodyLabels] ∧
      u.memory.allocations = (Context.prepare g).memory.allocations ∧
      u.memory.bytes = (Context.prepare g).memory.bytes ∧
      u.memory.dead = (Context.prepare g).memory.dead ∧
      u.memory.stdout = (Context.prepare g).memory.stdout := by
  -- `cbv` leaves the two sides of the value equation equal up to the integer literal's form.
  cases g <;> cbv <;> exact ⟨rfl, trivial⟩

/-- **The entry is safe**: every run is the forced one, which ends normally. -/
public theorem safe (g : Getter) :
    ((Source.Elaboration.function g).source []).Safe (Context.prepare g) := by
  have h := halts g
  unfold endsInt at h
  split at h
  · rename_i hfin hrun
    split at h
    · rename_i v hc
      exact safe_of_forced (F := ⟨_, Source.Elaboration.function g, 0, [], 0, []⟩)
        (forcedRun_sound _ _ _ hrun).1 hc
    · cases h
  · cases h

end Silmaril.Proofs.Elf.Corpus.SqliteBuildQueries.Context
