module

import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabEntry.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundLowerCompose.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeResolve.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabEntry.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundLowerCompose.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeResolve.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Defs

/-! # Executable regression tests: the elaboration premise of the tree instance

These `#guard`s run production code in the interpreter. They are executable evidence on samples,
not proofs, and they do not discharge `hel` or `hty`.

* **The shape of `hel`:** production elaboration, as `funcStep` runs it on the tree's AST,
  returns exactly `[e.typedAt e.wax 3]`, compared by `repr`. The guards cover a leaf, a nested
  `i32` tree and an `i64` tree. Numbering from cell `4` instead does not match.
* **The conclusion:** production `Lower.lowerModule (treeAst t e)` followed by `resolveToCore`
  returns `treeMod t (e.code t)`. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.TreeLowerComposeTests

meta section

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

def elabShapedAt (t : Silmaril.Wasm.IntType) (e : OpTree) (c : Nat) : Bool :=
  match Elab.run { boundEnv t with globals := [] }
      (Elab.elabFuncWith (boundFieldCtx t [e.wax]).cfg ((treeSign t).params.map (·.desc))
        (treeSign t).results [e.wax] Loc.dummy none) with
  | .ok (ty, _) => reprStr ty == reprStr [e.typedAt e.wax c]
  | .error _ => false

def compiles (t : Silmaril.Wasm.IntType) (e : OpTree) : Bool :=
  match Lower.lowerModule (treeAst t e) >>= resolveToCore with
  | .ok w => reprStr w == reprStr (treeMod t (e.code t))
  | .error _ => false

def leaf : OpTree := .param 1
def nested : OpTree := .bin .add (.param 0) (.bin .mul (.param 1) (.param 0))
def wide : OpTree := .bin .sub (.bin .xor (.param 0) (.param 1)) (.param 1)

#guard elabShapedAt .i32 leaf 3 && elabShapedAt .i32 nested 3 && elabShapedAt .i64 wide 3
#guard !elabShapedAt .i32 nested 4
#guard compiles .i32 leaf && compiles .i32 nested && compiles .i64 wide

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.TreeLowerComposeTests
