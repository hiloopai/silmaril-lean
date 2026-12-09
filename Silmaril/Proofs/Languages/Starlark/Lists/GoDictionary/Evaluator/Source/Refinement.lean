module

public import Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.Source.Defs
import Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.Thms
import Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.Write.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Lists.GoDictionary.Evaluator.Source

open Silmaril.Languages.Starlark
open Silmaril.Languages.Starlark.Lists (State Outcome)
open Silmaril.Languages.Starlark.Lists.GoDictionary.TextHash (Seed)
open Silmaril.Languages.Starlark.Lists.GoDictionary
open Silmaril.Languages.Starlark.Lists.GoDictionary.Evaluator.Source

theorem assign_refines (program : Functions.Program) (host : Modules.Catalog) (seed : Seed) (name : String)
    (expression : Functions.Lowering.Expr) (state : State) (out : Modules.Result Unit)
    (observed : (assign program seed name expression state).toCanonical = some out) :
    Modules.runCommand program host (.exec (.assignExpr name expression)) state = out := by
  have canonical : Modules.runCommand program host (.exec (.assignExpr name expression)) state =
      Modules.afterCode (Outcome.resume
        (Functions.Lowering.denoteExpr program (List.range program.size) expression state)
        (fun value reached => .ok .next (reached.write (Modules.globalSlot name) value))) := by
    simp only [Modules.runCommand, Modules.TopCode.body, Functions.run]
    rw [Functions.denoteBody]
  rw [canonical]
  cases checked : Evaluator.eval program seed expression state with
  | ok value reached =>
    have agrees := Evaluator.eval_refines program seed expression state (.ok value reached)
      (by rw [checked]; rfl)
    rw [agrees]
    simpa only [assign, checked, Result.toCanonical, Option.some.injEq, Modules.afterCode, Outcome.resume] using observed
  | error error reached =>
    cases error with
    | outside =>
      simp only [assign, checked, Result.toCanonical] at observed
      cases observed
    | runtime error =>
      have agrees := Evaluator.eval_refines program seed expression state (.error error reached)
        (by rw [checked]; rfl)
      rw [agrees]
      simpa only [assign, checked, Result.toCanonical, Option.some.injEq, Modules.afterCode, Outcome.resume] using observed

theorem assignIndex_refines (program : Functions.Program) (host : Modules.Catalog) (seed : Seed)
    (receiver subscript rhs : Functions.Lowering.Expr) (state : State) (out : Modules.Result Unit)
    (observed : (assignIndex program seed receiver subscript rhs state).toCanonical = some out) :
    Modules.runCommand program host (.exec (.setIndexExpr receiver subscript rhs)) state = out := by
  let run := Functions.Lowering.denoteExpr program (List.range program.size)
  have canonical : Modules.runCommand program host (.exec (.setIndexExpr receiver subscript rhs)) state =
      Modules.afterCode (Outcome.resume
        (Outcome.resume (run rhs state) (fun value afterRhs =>
          Outcome.resume (run receiver afterRhs) (fun target afterReceiver =>
            Outcome.resume (run subscript afterReceiver) (fun key => Lists.writePlainIndex target key value))))
        (fun _ reached => .ok .next reached)) := by
    simp only [Modules.runCommand, Modules.TopCode.body, Functions.run]
    rw [Functions.denoteBody]
    change Modules.afterCode (Outcome.resume (run rhs state) (fun value afterRhs =>
      Outcome.resume (run receiver afterRhs) fun target afterReceiver =>
        Outcome.resume (run subscript afterReceiver) fun key reached =>
          Outcome.resume (Lists.writePlainIndex target key value reached) fun _ next => .ok .next next)) = _
    cases run rhs state with
    | error => rfl
    | ok value afterRhs =>
      simp only [Outcome.resume]
      cases run receiver afterRhs with
      | error => rfl
      | ok target afterReceiver =>
        simp only
        cases run subscript afterReceiver <;> rfl
  rw [canonical]
  cases checked : Evaluator.Write.eval program seed receiver subscript rhs state with
  | ok doneValue reached =>
    cases doneValue
    have agrees := Evaluator.Write.eval_refines program seed receiver subscript rhs state (.ok () reached)
      (by rw [checked]; rfl)
    change (Outcome.resume (run rhs state) _) = _ at agrees
    rw [agrees]
    simpa only [assignIndex, checked, Result.toCanonical, Option.some.injEq, Modules.afterCode,
      Outcome.resume] using observed
  | error error reached =>
    cases error with
    | outside =>
      simp only [assignIndex, checked, Result.toCanonical] at observed
      cases observed
    | runtime error =>
      have agrees := Evaluator.Write.eval_refines program seed receiver subscript rhs state (.error error reached)
        (by rw [checked]; rfl)
      change (Outcome.resume (run rhs state) _) = _ at agrees
      rw [agrees]
      simpa only [assignIndex, checked, Result.toCanonical, Option.some.injEq, Modules.afterCode,
        Outcome.resume] using observed

private theorem commands_refines (program : Functions.Program) (host : Modules.Catalog) (seed : Seed)
    (commands : List Modules.Command) (state : State) (out : Modules.Result Unit)
    (observed : (runCommands program host seed commands state).toCanonical = some out) :
    Modules.runCommands program host commands state = out := by
  induction commands generalizing state with
  | nil => cases observed
  | cons first rest ih =>
    cases rest with
    | nil =>
      cases first with
      | load => cases observed
      | exec code =>
        cases code <;> try (cases observed)
        case assignExpr name expression =>
          rw [Modules.runCommands, assign_refines program host seed name expression state out observed]
          cases out with
          | ok doneValue reached => cases doneValue; rfl
          | error => rfl
        case setIndexExpr receiver subscript rhs =>
          rw [Modules.runCommands, assignIndex_refines program host seed receiver subscript rhs state out observed]
          cases out with
          | ok doneValue reached => cases doneValue; rfl
          | error => rfl
    | cons second rest =>
      rw [Modules.runCommands]
      cases stepped : Modules.runCommand program host first state with
      | error error reached =>
        simpa only [runCommands, stepped, Result.toCanonical, Option.some.injEq] using observed
      | ok doneValue reached =>
        cases doneValue
        exact ih reached (by simpa only [runCommands, stepped] using observed)

theorem initialize_refines (program : Functions.Program) (host : Modules.Catalog) (seed : Seed)
    (source : Modules.Source) (caller : State) (out : Modules.Result Modules.Published)
    (observed : (initializeModule program host seed source caller).toCanonical = some out) :
    Modules.initializeModule program host source caller = out := by
  cases validated : Modules.validateSource program source with
  | error error =>
    simpa only [initializeModule, Modules.initializeModule, validated, Result.toCanonical, Option.some.injEq]
      using observed
  | ok doneValue =>
    cases doneValue
    rw [Modules.initializeModule, validated]
    have finishRun := commands_refines program host seed source.commands (Modules.enter source caller)
    cases ran : runCommands program host seed source.commands (Modules.enter source caller) with
    | ok doneValue reached =>
      cases doneValue
      rw [finishRun (.ok () reached) (by rw [ran]; rfl)]
      simpa only [initializeModule, validated, ran, finish, Modules.finish, Result.ofCanonical,
        Result.toCanonical, Option.some.injEq] using observed
    | error failure reached =>
      cases failure with
      | inr reason =>
        simp only [initializeModule, validated, ran, finish, Result.toCanonical] at observed
        cases observed
      | inl error =>
        rw [finishRun (.error error reached) (by rw [ran]; rfl)]
        simpa only [initializeModule, validated, ran, finish, Modules.finish, Result.ofCanonical,
          Result.toCanonical, Option.some.injEq] using observed

theorem runUtf8_refines (seed : Seed) (source : ByteArray)
    (out : Modules.Result Modules.Published)
    (observed : (runUtf8 seed source).map Result.toCanonical = .ok (some out)) :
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

end Silmaril.Proofs.Languages.Starlark.Lists.GoDictionary.Evaluator.Source
