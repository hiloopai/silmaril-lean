module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWax.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ETrees.Defs

@[expose] public section

/-! # The `STree` source-facing ETree packaging

`STree` is the shared all-`i32` model with nested value blocks and value `if`s. This module
packages each tree as the existing production `ETree` profile so the decompiler and renderer can
be stated against the public `etreesMod`/`etreesAst` interface. No parser or lowering proof lives
here.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

/-- The existing production `ETree` corresponding to a shared `STree`. -/
def STree.toE : STree → ETree
  | .local k => .local k.val
  | .bin o a b => .bin .i32 o a.toE b.toE
  | .blk e => .block (.int .i32) e.toE
  | .ite c a b => .ite (.int .i32) c.toE a.toE b.toE

/-- The production function profile for one `STree` body. -/
def stEFn (e : STree) : EFn :=
  (([.int .i32, .int .i32], .int .i32), e.toE)

/-- The expected decompiled AST of the `STree` module. -/
def stAst (e : STree) : Module Loc :=
  etreesAst [("run", stEFn e)]

end Silmaril.Wasm.Wax.Full.Decompile.Param
