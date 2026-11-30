module

import Silmaril.Compiler.Clang.Json.Defs
import Silmaril.Compiler.C.WordDiamond.Example
meta import Silmaril.Compiler.Clang.Json.Defs
meta import Silmaril.Compiler.C.WordDiamond.Example

namespace Silmaril.Compiler.C.WordDiamond.Extraction

open Silmaril.Clang

private def ulongType : QualType := ⟨"unsigned long", none, none⟩

private def functionType : QualType :=
  ⟨"unsigned long (unsigned long, unsigned long)", none, none⟩

private def requireKind (kind : Kind) (node : Node) : Except String Header := do
  let some header := node.header? | throw s!"expected {kind}"
  unless header.kind == kind do throw s!"expected {kind}, found {header.kind}"
  return header

/-- Match formal parameter identity through Clang's declaration references. -/
private def parameter (formals : Array DeclRef) (node : Node) : Except String Parameter := do
  let cast ← requireKind .implicitCastExpr node
  unless cast.type == some ulongType && cast.valueCategory == some "prvalue" &&
      cast.castKind == some "LValueToRValue" do
    throw "expected an unsigned-long lvalue-to-rvalue conversion"
  let #[operand] := node.children | throw "expected a converted parameter"
  let ref ← requireKind .declRefExpr operand
  unless operand.children.isEmpty && ref.type == some ulongType &&
      ref.valueCategory == some "lvalue" do
    throw "expected an unqualified unsigned-long parameter reference"
  let some decl := ref.referencedDecl | throw "missing referenced declaration"
  if formals[0]? == some decl then return .first
  if formals[1]? == some decl then return .second
  throw "reference outside the formal parameters"

private def binary {Op : Type} (resultType : QualType) (operator : String → Option Op)
    (formals : Array DeclRef) (node : Node) : Except String (Binary Op) := do
  let header ← requireKind .binaryOperator node
  unless header.type == some resultType && header.valueCategory == some "prvalue" do
    throw "unexpected binary result type"
  let some op := header.opcode.bind operator | throw "unsupported binary operator"
  let #[left, right] := node.children | throw "expected two operands"
  return ⟨op, ← parameter formals left, ← parameter formals right⟩

private def comparison : String → Option Comparison
  | "==" => some .eq
  | "!=" => some .ne
  | _ => none

private def arithmetic : String → Option Arithmetic
  | "+" => some .add
  | "-" => some .sub
  | _ => none

private def arm (formals : Array DeclRef) (node : Node) : Except String (Binary Arithmetic) := do
  let _ ← requireKind .returnStmt node
  let #[expression] := node.children | throw "expected a single return expression"
  binary ulongType arithmetic formals expression

private def formal (node : Node) : Except String (DeclRef × String) := do
  let header ← requireKind .parmVarDecl node
  unless header.type == some ulongType && header.storageClass.isNone && node.children.isEmpty do
    throw "expected a plain unsigned-long parameter"
  let some name := header.name | throw "expected a named parameter"
  return (⟨header.id, "ParmVarDecl", some name, header.type⟩, name)

private def project (tu : Node) : Except String (String × Array String × Range × Body) := do
  let _ ← requireKind .translationUnitDecl tu
  let explicit := tu.children.filter fun child => !(
    child.kind? == some .typedefDecl && child.header?.bind (·.isImplicit) == some true)
  let #[fn] := explicit | throw "expected exactly one explicit declaration"
  let declaration ← requireKind .functionDecl fn
  let some name := declaration.name | throw "expected a named function"
  unless declaration.type == some functionType && declaration.storageClass.isNone &&
      declaration.inline.isNone && declaration.variadic.isNone &&
      declaration.previousDecl.isNone && declaration.mangledName == some name do
    throw "expected an external unsigned-long binary function"
  let some span := declaration.range | throw "missing declaration span"
  let #[x, y, block] := fn.children | throw "expected two parameters and one definition body"
  let (left, leftName) ← formal x
  let (right, rightName) ← formal y
  unless left.id != right.id && leftName != rightName do throw "duplicate parameter"
  let formals := #[left, right]
  let _ ← requireKind .compoundStmt block
  let #[statement] := block.children | throw "expected one if/else statement"
  let condition ← requireKind .ifStmt statement
  unless condition.hasElse == some true && condition.hasInit.isNone && condition.hasVar.isNone do
    throw "expected an if/else without an initializer"
  let #[test, yes, no] := statement.children | throw "expected a test and both branches"
  let body := ⟨← binary ⟨"int", none, none⟩ comparison formals test,
    ← arm formals yes, ← arm formals no⟩
  return (name, #[leftName, rightName], span, body)

def check (json : String) : Except String (String × Body) := do
  let tree ← Json.decode json
  let (name, params, span, extracted) ← project tree
  unless Example.source.find? name == some extracted do
    throw "projected body does not match the checked Lean module"
  let .bare begin := span.begin | throw "expected a plain declaration beginning"
  let .bare last := span.end | throw "expected a plain declaration ending"
  let (some start, some stop, some length) := (begin.offset, last.offset, last.tokLen)
    | throw "missing declaration byte offsets"
  let decl := s!"{name} : {functionType.qualType}, parameters {params.toList}, bytes [{start}, {stop + length})"
  return (decl, extracted)

end Silmaril.Compiler.C.WordDiamond.Extraction

public def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: Extract.lean CLANG_AST_JSON"; return 2
  match Silmaril.Compiler.C.WordDiamond.Extraction.check (← IO.FS.readFile path) with
  | .ok (decl, candidate) =>
    IO.println decl
    IO.println (reprStr candidate)
    return 0
  | .error error =>
    IO.eprintln error
    return 1
