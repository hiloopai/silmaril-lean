module

import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeModuleParse.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeModuleParse.Defs

/-! # Executable regression tests: the open render/lex obligation on samples

These `#guard`s run in the interpreter. They are not proofs. They check that
`Task.renderLexTree t e` holds on samples: production `render` succeeds, and production `lex` of
the text yields exactly `treeKinds t e`. The samples are complete enumerations (`allTrees os d`:
every tree of depth at most `d` over `os`, with all child combinations):

* all 62 trees of depth at most 1 over all fifteen operators, at `i32` and `i64`;
* all 590 trees of depth at most 2 over `-`, `*` and `.rotl`, at `i32`.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeModuleParseTests

meta section

open Silmaril.Wasm.Wax.Full

def ops : List Silmaril.Wasm.IntBinOp :=
  [.add, .sub, .mul, .div .signed, .div .unsigned, .rem .signed, .rem .unsigned, .and, .or, .xor,
   .shl, .shr .signed, .shr .unsigned, .rotl, .rotr]

/-- Every tree of depth at most `d` over the operators `os`. -/
def allTrees (os : List Silmaril.Wasm.IntBinOp) : Nat → List OpTree
  | 0 => [.param 0, .param 1]
  | d + 1 => [.param 0, .param 1] ++ (os.flatMap fun o => (allTrees os d).flatMap fun a =>
      (allTrees os d).map fun b => OpTree.bin o a b)

def depth1 : List OpTree := allTrees ops 1
def depth2 : List OpTree := allTrees [.sub, .mul, .rotl] 2

def renderLexOk (t : Silmaril.Wasm.IntType) (e : OpTree) : Bool :=
  match Render.render (treeAst t e) with
  | .ok s => match lex s.toUTF8 with
    | .ok ts => ts.toList.map (·.tok) == treeKinds t e
    | .error _ => false
  | .error _ => false

#guard depth1.all (renderLexOk .i32)
#guard depth1.all (renderLexOk .i64)
#guard depth2.all (renderLexOk .i32)

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeModuleParseTests
