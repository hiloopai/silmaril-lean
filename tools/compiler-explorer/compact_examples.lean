module

import Silmaril.Compiler.C.Compact.Toolkit.Defs
import Silmaril.Compiler.C.Compact.Template.Examples
import CompilesToExamples.CompactLayout.Checks
meta import Silmaril.Compiler.C.Compact.Toolkit.Defs
meta import Silmaril.Compiler.C.Compact.Template.Examples
meta import CompilesToExamples.CompactLayout.Checks

namespace Silmaril.Tools.CompactExamples

open Silmaril.Compiler.C Silmaril.Compiler.C.Compact

def requireOk {Err Value : Type} (label : String) : Except Err Value → IO Value
  | .ok value => pure value
  | .error _ => throw (IO.userError label)

def require (label : String) (passed : Bool) : IO Unit :=
  unless passed do throw (IO.userError label)

def signed : IO Unit := do
  let text ← IO.FS.readFile "examples/compiles-to/straight/compact.sexp"
  let fn ← requireOk "signed-int decode" (Function.decode text)
  let value ← requireOk "signed-int execution" (fn.run #[1, 2, 3])
  require "signed-int bytes or result differ" (fn.encode == text && value == 6)
  IO.println s!"signed int: add3(1, 2, 3) = {value}"

def scalar : IO Unit := do
  let text ← IO.FS.readFile "tests/cerberus/compact-c-scalars/cast-unsigned.sexp"
  let (scope, expr) ← requireOk "scalar decode" (Scalar.ErasedExpr.decode text)
  let admitted ← requireOk "scalar admission" (expr.admit scope .int)
  let value ← requireOk "scalar narrowing" (admitted.eval (Scalar.Env.ofRead fun index =>
    if index == 0 then some 257 else none))
  require "scalar bytes or result differ" (expr.encode scope == text && value == 1)
  IO.println s!"scalar: narrowing 257 through unsigned char to int = {value}"

def layout : IO Unit := do
  let text ← IO.FS.readFile "examples/compiles-to/compact-layout/member.sexp"
  let expr ← requireOk "layout decode" (Layout.Expr.decode text)
  let view ← requireOk "layout projection"
    (CompilesToExamples.CompactLayout.projectMember CompilesToExamples.CompactLayout.ail)
  let value ← requireOk "layout read" (Layout.evalValue expr view.compact)
  let .signed .sint result := value | throw (IO.userError "expected a signed-int field")
  require "layout bytes or result differ" (expr.encode == text && result == 37)
  IO.println s!"layout: the seeded padded struct's signed-int member = {result}"

def applyTemplate (program : Template.Program) (filling : Template.Filling)
    (argument : Int) : IO Int := do
  let step ← requireOk "template instantiation" (program.inspect filling #[argument])
  let (control, _) ← requireOk "instantiated template execution" step
  match control with
  | .returned value => pure value
  | .next => throw (IO.userError "template did not return")

def template : IO Unit := do
  let text ← IO.FS.readFile "examples/compiles-to/compact-template/doubling.sexp"
  let program ← requireOk "template decode" (Template.Program.decode text)
  let copied ← applyTemplate program Template.copyArgument 20
  let tested ← applyTemplate program Template.testArgument 20
  let early ← applyTemplate program Template.testArgument 0
  require "template bytes or results differ" (program.encode == text && copied == 40 && tested == 2 && early == 9)
  IO.println s!"template: copy filling on 20 = {copied}; test filling on 20 = {tested}, on 0 = {early}"

end Silmaril.Tools.CompactExamples

public def main : IO Unit := do
  Silmaril.Tools.CompactExamples.signed
  Silmaril.Tools.CompactExamples.scalar
  Silmaril.Tools.CompactExamples.layout
  Silmaril.Tools.CompactExamples.template
