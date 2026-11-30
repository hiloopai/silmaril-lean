module

public import Silmaril.Compiler.C.Compact.Scalar.Defs
public import Silmaril.Cerberus.Cabs.Wire.Defs

public section
namespace Silmaril.Compiler.C.Compact.Scalar

open Silmaril.Cerberus.Cabs.Wire

def IntType.tag : IntType → String
  | .schar => "i8"
  | .uchar => "u8"
  | .int => "i32"
  | .uint => "u32"
  | .long => "i64"
  | .ulong => "u64"

private def IntType.decode : Sx → Except String IntType
  | .node "i8" #[] => .ok .schar
  | .node "u8" #[] => .ok .uchar
  | .node "i32" #[] => .ok .int
  | .node "u32" #[] => .ok .uint
  | .node "i64" #[] => .ok .long
  | .node "u64" #[] => .ok .ulong
  | _ => .error "invalid compact scalar type"

private def IntType.emit (ty : IntType) : Out → Out := fun out => out |> open_ ty.tag |> close

private def ErasedExpr.emit : ErasedExpr → Out → Out
  | .literal ty value => fun out => out |> open_ "lit" |> arg ty.emit |> arg (emitInt value) |> close
  | .slot ty index => fun out => out |> open_ "slot" |> arg ty.emit |> arg (emitNat index) |> close
  | .cast ty child => fun out => out |> open_ "cast" |> arg ty.emit |> arg child.emit |> close

private def ErasedExpr.readTree : Nat → Sx → Except String ErasedExpr
  | fuel + 1, .node tag children =>
    match tag, children.toList with
    | "lit", [ty, value] => return .literal (← IntType.decode ty) (← decodeInt value)
    | "slot", [ty, index] => return .slot (← IntType.decode ty) (← decodeNat index)
    | "cast", [ty, child] => return .cast (← IntType.decode ty) (← readTree fuel child)
    | _, _ => .error "invalid compact scalar expression"
  | _, _ => .error "invalid compact scalar expression or depth exceeded"

/-- Standalone scalar fixtures carry their slot types in the document. -/
def ErasedExpr.encode (scope : List IntType) (expr : ErasedExpr) : String :=
  "" |> open_ "compact-c-scalars-v1" |> arg (emitList IntType.emit scope) |> arg expr.emit
    |> close |> (·.push '\n')

/-- The wire reader admits at most 16 KiB, 256 slots and 256 expression nodes.
Dynamic signed-cast representability is checked by evaluation. -/
def ErasedExpr.decode (text : String) : Except String (List IntType × ErasedExpr) := do
  unless text.utf8ByteSize ≤ 16384 do throw "compact scalar wire size limit exceeded"
  let .node "compact-c-scalars-v1" #[scope, tree] ← read text.toUTF8
    | throw "expected compact-c-scalars-v1 document"
  let .node "$list" types := scope | throw "expected compact scalar scope"
  unless types.size ≤ slotLimit do throw "compact scalar scope limit exceeded"
  let types ← types.toList.mapM IntType.decode
  let expr ← readTree expressionLimit tree
  unless expr.scoped types do throw "literal or slot outside compact scalar scope"
  return (types, expr)

end Silmaril.Compiler.C.Compact.Scalar
