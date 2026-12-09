module

public import Silmaril.Languages.Starlark.Functions.Builtins.BytesElems.Invocation.Thms
public import Silmaril.Languages.Starlark.Functions.Lowering.Denotation.Thms
public import Silmaril.Languages.Starlark.Functions.Lowering.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.BytesElems

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Functions
open Silmaril.Languages.Starlark.Functions.Lowering
open Silmaril.Languages.Starlark.Functions.Builtins.BytesElems (Calls invokes_iff)

theorem evaluatesCall {program : Program} {available : List DeclarationId}
    {initial delivered expanded : State} {callee : Lowering.Expr} {positional : List Lowering.Expr} {keywords : List (String × Lowering.Expr)}
    {star starStar : Option Lowering.Expr} {values : List Value} {payload : Array UInt8} {actual : Actual}
    {out : Outcome Value}
    (operands : EvaluatesMany program available initial (sourceOperands callee positional keywords star starStar)
      (.ok (.builtin (.bytesElems payload) :: values) delivered))
    (expansion : Expands ((argumentShape positional keywords star starStar).collect values) delivered (.ok actual expanded))
    (call : Calls payload expanded actual out) :
    Evaluates program available initial (.call callee positional keywords star starStar) out :=
  .call operands (.expanded expansion (.builtin rfl (.primitive (by intro eq; cases eq) rfl rfl
    (.legacy rfl ((invokes_iff expanded payload actual out).mpr call)))))

end Silmaril.Proofs.Languages.Starlark.Functions.BytesElems
