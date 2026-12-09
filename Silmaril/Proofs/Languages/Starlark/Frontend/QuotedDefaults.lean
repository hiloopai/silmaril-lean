module

public import Silmaril.Languages.Starlark.Frontend.Module.Thms
public import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs
public import Silmaril.Languages.Starlark.Functions.Denotation.Defs
import all Silmaril.Languages.Starlark.Frontend.Module.Defs
import all Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs

public section

namespace Silmaril.Proofs.Languages.Starlark.Frontend.QuotedDefaults

open Silmaril.Languages.Starlark Frontend

theorem parse_retains {profile : FileProfile} {source : ByteArray} {parsed : Module.ParsedModule}
    (accepted : Module.parseUtf8WithProfile profile source = .ok parsed) :
    Module.parseUtf8WithQuotedDefaults profile source = .ok parsed := by
  cases commands : parseFileUtf8WithProfile profile source with
  | error diagnostic => simp [Module.parseUtf8WithProfile, commands, bind, Except.bind] at accepted
  | ok located =>
    rw [Module.parseUtf8WithProfile, commands] at accepted
    rw [Module.parseUtf8WithQuotedDefaults, parseFileUtf8WithQuotedDefaults_retains commands]
    exact accepted

theorem prepare_retains {profile : FileProfile} {sources : Array Module.Loader.TextEntry}
    {prepared : Module.Loader.Prepared}
    (accepted : Module.Loader.prepareWithProfile profile sources = .ok prepared) :
    Module.Loader.prepareWithQuotedDefaults profile sources = .ok prepared := by
  simp only [Module.Loader.prepareWithProfile, Module.Loader.prepareWithQuotedDefaults,
    Module.Loader.prepareUsing, ← Array.foldlM_toList] at accepted ⊢
  revert accepted
  generalize sources.toList = entries
  generalize ({} : Module.Loader.Prepared) = initial
  induction entries generalizing initial with
  | nil => exact id
  | cons entry entries ih =>
    cases parsed : Module.parseUtf8WithProfile profile entry.source with
    | error e =>
      simp [List.foldlM_cons, parsed, bind, Except.bind, Except.mapError]
    | ok source =>
      simp only [List.foldlM_cons, parsed, parse_retains parsed, bind, Except.bind, Except.mapError]
      split
      · exact id
      · exact ih _

open Module in
theorem lower_plain {parameter : LocatedParameter} {operand : CallOperand}
    {expr : Functions.Lowering.Resolve.SourceExpr}
    (present : parameter.defaultValue = some operand)
    (lowered : lowerOperand operand = .ok ⟨expr, []⟩) :
    lowerParameter parameter = .ok (⟨parameter.name, some (.plain expr)⟩, []) := by
  simp [lowerParameter, present, lowerPlacement_of_lowerOperand _ _ lowered,
    Option.mapM, Functor.map, Except.map, bind, Except.bind, pure, Except.pure, placedExpr]

open Functions Lists Iteration in
theorem define_exact (program : Program) (available : List DeclarationId) (target : Binding)
    (id : DeclarationId) (state : State) (values : List (String ⊕ Array UInt8))
    (defaults : defaultOperands program id = values.map fun value =>
      .atom (value.elim Code.string Code.bytes)) :
    denoteBody program available (.define target id) state =
      define program target id (values.map fun value => value.elim Value.string Value.bytes) state := by
  rw [denoteBody, defaults]
  suffices evaluated : (values.map fun value => Lowering.Expr.atom (value.elim Code.string Code.bytes)).mapM
        (Lowering.denoteExprWith program available fun plan next =>
          denoteBody program (withoutDeclaration available plan.id) plan.body next) state =
        .ok (values.map fun value => value.elim Value.string Value.bytes) state by
    dsimp only
    rw [evaluated]; rfl
  clear defaults target id
  generalize (fun (plan : Prepared available) next =>
    denoteBody program (withoutDeclaration available plan.id) plan.body next) = execute
  simp only [List.mapM_map]
  induction values with
  | nil => rfl
  | cons value values ih =>
    have head : Lowering.denoteExprWith program available execute
        (.atom (value.elim Code.string Code.bytes)) state =
        .ok (value.elim Value.string Value.bytes) state := by
      erw [Lowering.denoteExprWith.eq_def]
      cases value <;> rfl
    simp only [List.mapM_cons, List.map_cons, Function.comp_apply, bind, EStateM.bind,
      pure, EStateM.pure, head, ih]

end Silmaril.Proofs.Languages.Starlark.Frontend.QuotedDefaults
