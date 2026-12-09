module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumSource.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamNumSource

/-! # Decompile, render and parse the canonical `run()` constant module, at every numeric type

For every Wasm numeric type `t` (`i32`, `i64`, `f32`, `f64`) and every bit pattern
`b : BitVec t.width`, take the module `constModule (.num t) (numConst t b)` exporting
`run : () -> t` that returns `t.const b`.

* `decompile_constNum`: production `Convert.decompile` returns
  `constModuleAst (numWaxType t) (numLit t b)`.
* `sourcePrefix_constNum`: the production source prefix `RoundTrip.sourcePrefix` returns that AST,
  up to locations (`relocModule Loc.dummy`). The source prefix is decompile, `Render.render`, then
  `parseString`: UTF-8 bytes, production `lex`, production `parseTokens`.
* `sourcePrefix_constNum_sameUpToLoc`: the same, as `SameUpToLoc`.

There are no hypotheses: every type, every bit pattern (every NaN payload, infinity and signed
zero included), and no fuel or size side conditions. The four cases are the per-type theorems:
`sourcePrefix_constI32` (`ParseString`), `sourcePrefix_constI64` (`I64ModuleParse`),
`sourcePrefix_constF32` (`F32ModuleParse`) and `sourcePrefix_constF64` (`FloatModuleParse`).

Scope: only this canonical family, one module per type and bit pattern
(`constModule (.num t) (numConst t b)`: one final type `[] → [t]`, one function returning the
constant, exported as `run`). This is not a theorem about arbitrary modules or about Wasm binary
decoding. The result is stated up to locations (`relocModule Loc.dummy`, or `SameUpToLoc`). No
lowering or elaboration of the parsed module back to Wasm.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **Decompile** the canonical `run()` constant module. -/
theorem decompile_constNum (t : Silmaril.Wasm.NumType) (b : BitVec t.width) :
    Convert.decompile (constModule (.num t) (numConst t b)) =
      .ok (constModuleAst (numWaxType t) (numLit t b)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumSource.decompile_constNum t b

/-- **Source prefix** (decompile, render, parse) of the canonical `run()` constant module. -/
theorem sourcePrefix_constNum (t : Silmaril.Wasm.NumType) (b : BitVec t.width) :
    (RoundTrip.sourcePrefix (constModule (.num t) (numConst t b))).map (relocModule Loc.dummy) =
      .ok (constModuleAst (numWaxType t) (numLit t b)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumSource.sourcePrefix_constNum t b

/-- The source prefix, with `SameUpToLoc`. -/
theorem sourcePrefix_constNum_sameUpToLoc (t : Silmaril.Wasm.NumType) (b : BitVec t.width) :
    ∃ p, RoundTrip.sourcePrefix (constModule (.num t) (numConst t b)) = .ok p ∧
      SameUpToLoc p (constModuleAst (numWaxType t) (numLit t b)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumSource.sourcePrefix_constNum_sameUpToLoc t b

end Silmaril.Wasm.Wax.Full.Decompile.Param
