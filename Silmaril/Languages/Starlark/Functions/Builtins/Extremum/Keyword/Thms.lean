module

public import Silmaril.Languages.Starlark.Functions.Builtins.Extremum.Keyword.Defs
public import Silmaril.Languages.Starlark.Functions.Lowering.Thms
public import Silmaril.Languages.Starlark.Functions.Lowering.Denotation.Thms
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.ExtremumKeyword

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins.ExtremumKeyword

open Lists (ExtremumKind State)
open Lowering

/-- The executable test decides the unit-cost edit-script relation. -/
theorem within_iff (budget : Nat) (left right : List Char) :
    within budget left right = true ↔ Within budget left right :=
  Proofs.Languages.Starlark.Functions.Builtins.ExtremumKeyword.withinExact budget left right

/-- For admitted ASCII names the folded character length is the byte length
used by Go; the threshold is strict, not inclusive. -/
theorem suggestsKey_iff (name : String) :
    suggestsKey name = true ↔ ∃ edits, edits < ((fold name).length + 1) / 2 ∧
      Within edits (fold name) ['k','e','y'] :=
  Proofs.Languages.Starlark.Functions.Builtins.ExtremumKeyword.suggestionExact name

/-- Requires a positional operand and a successfully bound keyword prefix.
The unknown keyword wins before examining the suffix or the input iterable. -/
theorem unpack_first (kind : ExtremumKind) (first : Lists.Value) (rest : List Lists.Value)
    (earlier suffix : List (String × Lists.Value)) (seen : Option Lists.Value) (name : String) (value : Lists.Value)
    (prior : earlier.foldlM (unpackExtremumKey kind) none = .ok seen) (unknown : name ≠ "key") :
    unpackExtremum kind ⟨first :: rest, earlier ++ (name, value) :: suffix⟩ =
      .error (.extremumUnexpectedKeyword kind name) :=
  Proofs.Languages.Starlark.Functions.Builtins.ExtremumKeyword.unpackFirst kind first rest earlier suffix seen name value prior unknown

/-- The primitive rejection bypasses iterator acquisition and callback dispatch.
Direct and denotational evaluation return the reached expansion state exactly;
staging preserves its observations up to scratch. -/
theorem call_rejects {program : Program} {available : List DeclarationId}
    {initial delivered reached : State} {callee : Lowering.Expr} {positional : List Lowering.Expr}
    {keywords : List (String × Lowering.Expr)} {star starStar : Option Lowering.Expr}
    {values : List Lists.Value} {actual : Actual} {kind : ExtremumKind} {name : String}
    (operands : EvaluatesMany program available initial (sourceOperands callee positional keywords star starStar)
      (.ok (.builtin (.extremum kind) :: values) delivered))
    (expansion : Expands ((argumentShape positional keywords star starStar).collect values) delivered (.ok actual reached))
    (failure : unpackExtremum kind actual = .error (.extremumUnexpectedKeyword kind name))
    (free : ScratchFree initial) (destination : Binding) (visible : ¬ Scratch 0 destination) (start : Nat := 0) :
    let call := Lowering.Expr.call callee positional keywords star starStar
    let out : Lists.Outcome Lists.Value := .error (.extremumUnexpectedKeyword kind name) reached
    denoteExpr program available call initial = out ∧ ExecExpr program available initial call out ∧
      ∃ staged, denoteBody program available (lower call destination start).code initial =
        .error (.extremumUnexpectedKeyword kind name) staged ∧ StateMatch 0 reached staged :=
  let eval := Proofs.Languages.Starlark.Functions.Builtins.ExtremumKeyword.evaluatesCall operands expansion failure
  let agrees := denoteExpr_eq_of_evaluates eval
  ⟨agrees, (execExpr_iff_denoteExpr ..).mpr agrees, lower_preserves eval free destination visible start⟩

end Silmaril.Languages.Starlark.Functions.Builtins.ExtremumKeyword
