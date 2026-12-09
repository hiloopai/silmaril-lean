module

public import Silmaril.Languages.Starlark.Modules.Loader.Operational.Defs
public import Silmaril.Languages.Starlark.Functions.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Modules.Loader

open Silmaril.Languages.Starlark.Functions
open Silmaril.Languages.Starlark.Modules (enter validateSource)
open Silmaril.Languages.Starlark.Modules.Loader

theorem denote_eq_of_runsWith {program : Program} {manifest : Manifest} {available : List Nat} {α : Type}
    {active : List ModuleId} {job : Job α} {s : Session} {out : Result α}
    (h : RunsWith program manifest available active job s out) :
    denoteWith program manifest available active job s = out := by
  induction h <;>
    (try have evaluated := (exec_iff_denoteBody _ _ _ _ _).mp (by assumption)) <;>
    simp_all only [denoteWith, resume, ite_true, ite_false, dite_true, dite_false]

theorem runsWith_denote (program : Program) (manifest : Manifest) (available : List Nat)
    (active : List ModuleId) {α : Type} (job : Job α) (s : Session) :
    RunsWith program manifest available active job s (denoteWith program manifest available active job s) := by
  cases job with
  | «initialize» id =>
    rw [denoteWith]
    by_cases seen : id ∈ active
    · simpa only [ite_eq_left seen] using RunsWith.cycle (program := program) (manifest := manifest) (s := s) seen
    · simp only [ite_eq_right seen]
      cases cached : s.cache.lookup id with
      | some published => exact .cached seen cached
      | none =>
        by_cases bound : id < manifest.size
        · simp only [dite_eq_left bound]
          cases valid : validateSource program manifest[id].source with
          | error error => exact .reject bound seen cached valid
          | ok checked =>
            cases checked
            exact .initialize bound seen cached valid
              (runsWith_denote program manifest available (id :: active) (.commands id manifest[id].source.commands)
                { s with runtime := enter manifest[id].source s.runtime })
        · simpa only [dite_eq_right bound] using
            RunsWith.unknownModule (program := program) (s := s) seen cached bound
  | command requester command =>
    cases command with
    | exec code =>
      rw [denoteWith]
      exact .exec ((exec_iff_denoteBody _ _ _ _ _).mpr rfl)
    | load label imports =>
      rw [denoteWith]
      cases found : resolve manifest requester label with
      | none => exact .missingLabel found
      | some id =>
        have dep := runsWith_denote program manifest available active (.initialize id) s
        cases result : denoteWith program manifest available active (.initialize id) s with
        | error error next =>
          simpa only [result, resume] using RunsWith.loadFailed (imports := imports) found (result ▸ dep)
        | ok published next =>
          simpa only [result, resume] using RunsWith.load (imports := imports) found (result ▸ dep)
  | commands requester steps =>
    cases steps with
    | nil =>
      rw [denoteWith]
      exact .done
    | cons first rest =>
      rw [denoteWith]
      have step := runsWith_denote program manifest available active (.command requester first) s
      cases result : denoteWith program manifest available active (.command requester first) s with
      | error error next => exact .failed (result ▸ step)
      | ok checked next =>
        cases checked
        exact .step (result ▸ step) (runsWith_denote program manifest available active (.commands requester rest) next)
termination_by ((pending manifest active).length, job.weight)
decreasing_by
  all_goals first
    | apply Prod.Lex.left; exact pending_length_lt manifest active _ (by assumption) (by assumption)
    | apply Prod.Lex.right; simp [Job.weight]

theorem denote_eq_of_runs {program : Program} {manifest : Manifest} {α : Type}
    {active : List ModuleId} {job : Job α} {s : Session} {out : Result α}
    (h : Runs program manifest active job s out) : denote program manifest active job s = out :=
  denote_eq_of_runsWith h

theorem runs_denote (program : Program) (manifest : Manifest) (active : List ModuleId)
    {α : Type} (job : Job α) (s : Session) : Runs program manifest active job s (denote program manifest active job s) :=
  runsWith_denote program manifest (List.range program.size) active job s

end Silmaril.Proofs.Languages.Starlark.Modules.Loader
