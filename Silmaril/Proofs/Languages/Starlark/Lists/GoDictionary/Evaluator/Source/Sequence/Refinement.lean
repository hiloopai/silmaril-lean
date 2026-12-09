module

public import Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.Source.Sequence.Defs
import Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.Source.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Lists.GoDictionary.Evaluator.Source.Sequence

open Silmaril.Languages.Starlark
open Silmaril.Languages.Starlark.Lists (State)
open Silmaril.Languages.Starlark.Lists.GoDictionary.TextHash (Seed)
open Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator
open Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.Source.Sequence

private theorem projectCanonical {α : Type} (out : Modules.Result α) :
    (Source.Result.ofCanonical out).toCanonical = some out := by
  cases out <;> rfl

theorem runCommand_refines (program : Functions.Program) (host : Modules.Catalog) (seed : Seed)
    (command : Modules.Command) (state : State) (out : Modules.Result Unit)
    (observed : (runCommand program host seed command state).toCanonical = some out) :
    Modules.runCommand program host command state = out := by
  cases command with
  | load => exact Option.some.inj ((projectCanonical _).symm.trans observed)
  | exec code =>
    cases code <;> try (exact Option.some.inj ((projectCanonical _).symm.trans observed))
    case assignExpr name expression =>
      cases selected : selectsRead expression with
      | false => simpa only [runCommand, selected, Bool.false_eq_true, ite_false, projectCanonical,
          Option.some.injEq] using observed
      | true =>
        apply Source.assign_refines program host seed name expression state out
        simpa only [runCommand, selected, ite_true] using observed
    case setIndexExpr receiver key rhs =>
      exact Source.assignIndex_refines program host seed receiver key rhs state out observed

theorem runCommands_refines (program : Functions.Program) (host : Modules.Catalog) (seed : Seed)
    (commands : List Modules.Command) (state : State) (out : Modules.Result Unit)
    (observed : (runCommands program host seed commands state).toCanonical = some out) :
    Modules.runCommands program host commands state = out := by
  induction commands generalizing state with
  | nil => exact Option.some.inj observed
  | cons first rest ih =>
    rw [Modules.runCommands]
    cases ran : runCommand program host seed first state with
    | ok doneValue reached =>
      cases doneValue
      have agrees := runCommand_refines program host seed first state (.ok () reached) (by rw [ran]; rfl)
      rw [agrees]
      exact ih reached (by simpa only [runCommands, ran] using observed)
    | error failure reached =>
      cases failure with
      | inl error =>
        have agrees := runCommand_refines program host seed first state (.error error reached)
          (by rw [ran]; rfl)
        rw [agrees]
        simpa only [runCommands, ran, Source.Result.toCanonical, Option.some.injEq] using observed
      | inr reason =>
        simp only [runCommands, ran, Source.Result.toCanonical] at observed
        cases observed

theorem runCommands_append (program : Functions.Program) (host : Modules.Catalog) (seed : Seed)
    (earlier later : List Modules.Command) (state : State) :
    runCommands program host seed (earlier ++ later) state =
      match runCommands program host seed earlier state with
      | .ok () reached => runCommands program host seed later reached
      | .error error reached => .error error reached := by
  induction earlier generalizing state with
  | nil => rfl
  | cons first rest ih =>
    simp only [List.cons_append, runCommands]
    cases ran : runCommand program host seed first state with
    | error => rfl
    | ok doneValue reached => cases doneValue; exact ih reached

theorem first_failure (program : Functions.Program) (host : Modules.Catalog) (seed : Seed)
    (commands : List Modules.Command) (state : State) (failure : Sum Modules.Error Rejection) (reached : State)
    (failed : runCommands program host seed commands state = .error failure reached) :
    ∃ (earlier : List Modules.Command) (command : Modules.Command) (later : List Modules.Command) (before : State),
      commands = earlier ++ command :: later ∧
      runCommands program host seed earlier state = .ok () before ∧
      Modules.runCommands program host earlier state = .ok () before ∧
      runCommand program host seed command before = .error failure reached := by
  have split :
      ∃ (earlier : List Modules.Command) (command : Modules.Command) (later : List Modules.Command) (before : State),
        commands = earlier ++ command :: later ∧
        runCommands program host seed earlier state = .ok () before ∧
        runCommand program host seed command before = .error failure reached := by
    induction commands generalizing state with
    | nil => cases failed
    | cons first rest ih =>
      cases ran : runCommand program host seed first state with
      | error error next =>
        exact ⟨[], first, rest, state, rfl, rfl, by simpa only [runCommands, ran] using failed⟩
      | ok doneValue next =>
        cases doneValue
        obtain ⟨earlier, command, later, before, whole, successful, stopped⟩ :=
          ih next (by simpa only [runCommands, ran] using failed)
        exact ⟨first :: earlier, command, later, before, by rw [whole]; rfl,
          by simpa only [runCommands, ran] using successful, stopped⟩
  obtain ⟨earlier, command, later, before, whole, successful, stopped⟩ := split
  exact ⟨earlier, command, later, before, whole, successful,
    runCommands_refines program host seed earlier state (.ok () before) (by rw [successful]; rfl), stopped⟩

private theorem finish_projection (source : Modules.Source) (caller : State) (body : Source.Result Unit) :
    (Source.finish source caller body).toCanonical = body.toCanonical.map (Modules.finish source caller) := by
  cases body with
  | ok doneValue reached =>
    cases doneValue
    exact projectCanonical (Modules.finish source caller (.ok () reached))
  | error failure reached => cases failure <;> rfl

theorem initialize_refines (program : Functions.Program) (host : Modules.Catalog) (seed : Seed)
    (source : Modules.Source) (caller : State) (out : Modules.Result Modules.Published)
    (observed : (initializeModule program host seed source caller).toCanonical = some out) :
    Modules.initializeModule program host source caller = out := by
  cases validated : Modules.validateSource program source with
  | error error =>
    simpa only [initializeModule, Modules.initializeModule, validated, Source.Result.toCanonical,
      Option.some.injEq] using observed
  | ok doneValue =>
    cases doneValue
    simp only [initializeModule, validated, finish_projection] at observed
    cases result : (runCommands program host seed source.commands (Modules.enter source caller)).toCanonical with
    | none => simp [result] at observed
    | some body =>
      have agrees := runCommands_refines program host seed source.commands (Modules.enter source caller) body result
      simpa only [Modules.initializeModule, validated, agrees, result, Option.map_some, Option.some.injEq]
        using observed

theorem intake_error_iff (seed : Seed) (source : ByteArray) (error : Frontend.Module.IntakeError) :
    runUtf8 seed source = .error error ↔ Frontend.Module.runUtf8 source = .error error := by
  cases parsed : Frontend.Module.parseUtf8 source with
  | error fault =>
    have legacy : Frontend.Module.parseUtf8With .legacy source = .error fault := parsed
    simp [runUtf8, Frontend.Module.runUtf8, Frontend.Module.runUtf8With, parsed, legacy,
      Except.mapError, bind, Except.bind]
  | ok file =>
    have legacy : Frontend.Module.parseUtf8With .legacy source = .ok file := parsed
    cases checked : Modules.Resolve.resolve file.toCommands <;>
      simp [runUtf8, Frontend.Module.runUtf8, Frontend.Module.runUtf8With, Frontend.Module.ParsedModule.run,
        Modules.Resolve.runModule, parsed, legacy, checked, Except.mapError, bind, Except.bind, pure, Except.pure]

theorem runUtf8_refines (seed : Seed) (source : ByteArray) (out : Modules.Result Modules.Published)
    (observed : (runUtf8 seed source).map Source.Result.toCanonical = .ok (some out)) :
    Frontend.Module.runUtf8 source = .ok out := by
  cases parsed : Frontend.Module.parseUtf8 source with
  | error error => simp [runUtf8, parsed, Except.map, Except.mapError, bind, Except.bind] at observed
  | ok file =>
    cases checked : Modules.Resolve.resolve file.toCommands with
    | error error => simp [runUtf8, parsed, checked, Except.map, Except.mapError, bind, Except.bind] at observed
    | ok resolved =>
      have projected : (initializeModule resolved.program (fun _ => none) seed resolved.source {}).toCanonical =
          some out := by
        simpa [runUtf8, parsed, checked, Except.map, Except.mapError, bind, Except.bind, pure, Except.pure]
          using observed
      change Frontend.Module.parseUtf8With .legacy source = .ok file at parsed
      simp [Frontend.Module.runUtf8, Frontend.Module.runUtf8With, Frontend.Module.ParsedModule.run,
        Modules.Resolve.runModule, parsed, checked, Except.mapError, bind, Except.bind,
        initialize_refines _ _ _ _ _ _ projected]

end Silmaril.Proofs.Languages.Starlark.Lists.GoDictionary.Evaluator.Source.Sequence
