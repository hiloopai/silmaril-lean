module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstParse.Thms
public import Silmaril.Wasm.Wax.Full.LexInt.GConst.Thms

@[expose] public section

/-! # The production source prefix of the immutable `i32` constant-global module

For every literal `b`, the production source prefix of `gConstI32 b` returns a module that is
`SameUpToLoc` the decompiled AST `gConstAst b`. The prefix is `RoundTrip.sourcePrefix`:
`Convert.decompile`, then `Render.render`, then `parseString`. No hypotheses remain.

This composes `sourcePrefix_gConstI32_of_lex` (#8929, built on the render equation #8925 and the
parser boundary `parseGConst`) with the lexer lane's `LexInt.lexGConst` (#8931).

**Scope.** Decompile, render and parse only. There is no lowering, no compile-back and no
general globals profile. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **The production source prefix**, every literal, unconditional. -/
theorem sourcePrefix_gConstI32 (b : BitVec 32) :
    ∃ p, RoundTrip.sourcePrefix (gConstI32 b) = .ok p ∧ SameUpToLoc p (gConstAst b) :=
  sourcePrefix_gConstI32_of_lex b (LexInt.lexGConst b)

end Silmaril.Wasm.Wax.Full.Decompile.Param
