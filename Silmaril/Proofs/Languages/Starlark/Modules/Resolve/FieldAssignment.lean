module

public import Silmaril.Languages.Starlark.Modules.Resolve.Defs

public section

namespace Silmaril.Proofs.Languages.Starlark.Modules.Resolve.FieldAssignment

open Silmaril.Languages.Starlark.Functions
open Silmaril.Languages.Starlark.Modules.Resolve
open Silmaril.Languages.Starlark.Functions.Lowering.Resolve (Context)

theorem ordered (context : Context) (source : FieldAssignment CompExpr)
    (initial middle final : Program) (rhs receiver : Comprehensions.Expression)
    (rhsReads receiverReads : List Silmaril.Languages.Starlark.Binding)
    (first : elaborateAssignmentRhs context source.rhs initial = .ok ((rhs, rhsReads), middle))
    (second : elaborateAssignmentRhs context source.receiver middle = .ok ((receiver, receiverReads), final)) :
    elaborateFieldAssignment context source initial =
      .ok (⟨⟨source.site, rhs, receiver⟩, rhsReads ++ receiverReads⟩, final) := by
  simp [elaborateFieldAssignment, bind, StateT.bind, Except.bind, first, second, pure, StateT.pure, Except.pure]

private theorem rejects (block : BlockContext) (source : FieldAssignment CompExpr) (program : Program)
    (disabled : block.reads.profile.fieldStore = false) :
    ∃ error, elaborateCommand block (.setField source) program = .error error := by
  rw [elaborateCommand_setField]
  cases elaborateFieldAssignment block.reads source program with
  | error error => exact ⟨error, rfl⟩
  | ok result => exact ⟨.unsupportedFieldStore result.1.assignment.site, by simp [disabled]⟩

private theorem commandsReject (block : BlockContext) (before suffix : List Command)
    (source : FieldAssignment CompExpr) (initial : Program)
    (disabled : block.reads.profile.fieldStore = false) :
    ∃ error, ((before ++ .setField source :: suffix).mapM (elaborateCommand block)) initial = .error error := by
  induction before generalizing initial with
  | nil =>
    obtain ⟨error, refused⟩ := rejects block source initial disabled
    exact ⟨error, by simp [List.mapM_cons, bind, StateT.bind, Except.bind, refused]⟩
  | cons head previous ih =>
    cases step : elaborateCommand block head initial with
    | error error => exact ⟨error, by simp [List.mapM_cons, bind, StateT.bind, Except.bind, step]⟩
    | ok result =>
      obtain ⟨error, refused⟩ := ih result.2
      exact ⟨error, by simp [List.mapM_cons, bind, StateT.bind, Except.bind, step, refused]⟩

theorem moduleRejects (before suffix : List Command) (source : FieldAssignment CompExpr)
    (host : Silmaril.Languages.Starlark.Modules.Catalog) (caller : Silmaril.Languages.Starlark.Lists.State)
    (linked : Program) (profile : Silmaril.Languages.Starlark.Functions.Lowering.Resolve.Profile)
    (disabled : profile.fieldStore = false) :
    let commands := before ++ .setField source :: suffix
    ∃ error, resolve commands linked profile = .error error ∧
      runModule commands host caller linked profile = .error error := by
  let commands := before ++ .setField source :: suffix
  obtain ⟨error, refused⟩ := commandsReject (moduleBlock commands profile) before suffix source linked disabled
  have checked : resolve commands linked profile = .error error := by
    simp [resolve, elaborateCommands, commands, refused]
  refine ⟨error, checked, ?_⟩
  change runModule commands host caller linked profile = .error error
  simp [runModule, checked]

end Silmaril.Proofs.Languages.Starlark.Modules.Resolve.FieldAssignment
