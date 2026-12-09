module

public import Silmaril.Languages.Starlark.Functions.Builtins.Thms
public import Silmaril.Languages.Starlark.Functions.Lowering.Denotation.Thms
public import Silmaril.Languages.Starlark.Functions.Lowering.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.FrozenListAppend

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Functions
open Silmaril.Languages.Starlark.Functions.Lowering

theorem reached {state : State} {address : Address} {rows : List Value} (value : Value)
    (found : state.heap[address]? = some ⟨.list rows, true⟩) :
    Builtins.Invokes state (.listAppend address) ⟨[value], []⟩ (.error (.frozenListAppend address) state) :=
  .listAppend (.frozen found)

theorem evaluatesCall {program : Program} {available : List DeclarationId}
    {initial delivered expanded : State} {callee : Lowering.Expr} {positional : List Lowering.Expr}
    {keywords : List (String × Lowering.Expr)} {star starStar : Option Lowering.Expr}
    {values rows : List Value} {address : Address} {value : Value}
    (operands : EvaluatesMany program available initial (sourceOperands callee positional keywords star starStar)
      (.ok (.builtin (.listAppend address) :: values) delivered))
    (expansion : Expands ((argumentShape positional keywords star starStar).collect values) delivered
      (.ok ⟨[value], []⟩ expanded))
    (found : expanded.heap[address]? = some ⟨.list rows, true⟩) :
    Evaluates program available initial (.call callee positional keywords star starStar)
      (.error (.frozenListAppend address) expanded) :=
  .call operands (.expanded expansion (.builtin rfl (.primitive (by intro eq; cases eq) rfl rfl
    (.legacy rfl (reached value found)))))

end Silmaril.Proofs.Languages.Starlark.Functions.FrozenListAppend
