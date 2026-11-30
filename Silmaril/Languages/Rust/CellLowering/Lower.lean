module

public import Silmaril.Languages.Rust.CellLowering.Defs

@[expose] public section

namespace Silmaril.Languages.Rust.CellLowering

def lowerCall (linkage : Linkage) (locals : Locals) (expr : Expr) :
    Except SourceError {call : LocatedCall // Call linkage locals expr call} := do
  match parts : callParts expr with
  | .error err => throw err
  | .ok (name, operands) =>
    match resolved : linkage.resolve locals name with
    | .error err => throw err
    | .ok binding =>
      if operands.length != binding.primitive.signature.params.length then
        throw ⟨expr.span, .wrongArity⟩
      match evaluated : operands.mapM (readOperand locals) with
      | .error err => throw err
      | .ok args =>
        match typed : binding.primitive.action args with
        | none => throw ⟨expr.span, .wrongArgumentType⟩
        | some action =>
          return ⟨⟨expr.span, binding, args, action⟩, .direct parts resolved evaluated typed⟩

def lowerTail (linkage : Linkage) (locals : Locals) (result : ValueType) (span : Span) :
    (tail : Option Expr) → Except SourceError {calls : Plan // Tail linkage locals result tail calls}
  | none =>
    if typed : result = .unit then
      .ok ⟨[], typed.symm ▸ Tail.absent⟩
    else .error ⟨span, .wrongResultType⟩
  | some expr => do
    if unit : isUnit expr = true then
      if typed : result = .unit then
        return ⟨[], typed.symm ▸ Tail.unit unit⟩
      else throw ⟨expr.span, .wrongResultType⟩
    else
      let ⟨call, checked⟩ ← lowerCall linkage locals expr
      if typed : call.binding.primitive.signature.result = result then
        return ⟨[call], .call checked typed⟩
      else throw ⟨expr.span, .wrongResultType⟩

def lowerBody (linkage : Linkage) (locals : Locals) (result : ValueType) (tail : Option Expr)
    (span : Span) :
    (stmts : List Stmt) → Except SourceError {calls : Plan // Body linkage locals result stmts tail calls}
  | [] => do
    let ⟨calls, checked⟩ ← lowerTail linkage locals result span tail
    return ⟨calls, .tail checked⟩
  | .empty _ :: rest => do
    let ⟨calls, checked⟩ ← lowerBody linkage locals result tail span rest
    return ⟨calls, .empty checked⟩
  | .exprSemi _ expr :: rest => do
    let ⟨call, checked⟩ ← lowerCall linkage locals expr
    let ⟨calls, restChecked⟩ ← lowerBody linkage locals result tail span rest
    return ⟨call :: calls, .call checked restChecked⟩
  | .letBind span .. :: _ | .letPattern span .. :: _ => .error ⟨span, .unsupportedStatement⟩
  | .externBlock _ block :: _ => .error ⟨block.span, .unsupportedStatement⟩

/-- Check and lower the Rust syntax to located native calls with a source derivation. -/
def lower (linkage : Linkage) (entry : FnItem) (inputs : List Value) :
    Except SourceError {plan : Plan // Lowers linkage entry inputs plan} := do
  match opened : openEntry entry inputs with
  | .error err => throw err
  | .ok (locals, result) =>
    let ⟨calls, checked⟩ ← lowerBody linkage locals result entry.body.tail entry.body.span
      entry.body.stmts
    return ⟨calls, .body opened checked⟩

end Silmaril.Languages.Rust.CellLowering
