module

public import Silmaril.Logic.Milawa.Admission.Defs
import Lean.Data.Json

public section

namespace Silmaril.Milawa.Wire

open Lean (Json toJson)

private def objectJson : Object → Json
  | .symbol name => .arr #[.str "symbol", .str name]
  | .nat value => .arr #[.str "nat", toJson value]
  | .cons car cdr => .arr #[.str "cons", objectJson car, objectJson cdr]

private def namesJson (names : List String) : Json :=
  .arr (names.toArray.map Json.str)

mutual
  private def termJson : Term → Json
    | .var name => .arr #[.str "var", .str name]
    | .quote value => .arr #[.str "quote", objectJson value]
    | .call name args => .arr #[.str "call", .str name, .arr (argsJson args).toArray]
    | .lambdaApp formals body actuals =>
      .arr #[.str "lambda", namesJson formals, termJson body, .arr (argsJson actuals).toArray]

  private def argsJson : Arguments → List Json
    | .nil => []
    | .cons head tail => termJson head :: argsJson tail
end

private def formulaJson : Formula → Json
  | .pequal lhs rhs => .arr #[.str "pequal", termJson lhs, termJson rhs]
  | .pnot arg => .arr #[.str "pnot", formulaJson arg]
  | .por lhs rhs => .arr #[.str "por", formulaJson lhs, formulaJson rhs]

/-- Serialize the completed state by table order. This write-only receipt is hashed by
the wrapper in its temporary workspace. Replay never reads it. -/
def writeStateReceipt (root : System.FilePath) (state : Admission.State) : IO Unit :=
  IO.FS.withFile (root / "state-receipt.jsonl") .write fun file => do
    let emit := fun (row : Array Json) => file.putStrLn (Json.arr row).compress
    let ctx := state.context
    emit #[.str "milawa-level1-state-v1", .bool ctx.baseEval, .bool ctx.induction]
    for (name, arity) in ctx.arities do
      emit #[.str "arity", .str name, toJson arity]
    for formula in ctx.axioms do
      emit #[.str "axiom", formulaJson formula]
    for formula in ctx.theorems do
      emit #[.str "theorem", formulaJson formula]
    for (name, key) in state.definitions do
      match key with
      | .reserved => emit #[.str "reserved", .str name]
      | .function formals body =>
        emit #[.str "definition", .str name, namesJson formals, objectJson body]

end Silmaril.Milawa.Wire
