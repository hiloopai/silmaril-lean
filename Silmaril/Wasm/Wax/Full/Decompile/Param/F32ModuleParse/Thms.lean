module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32Parse.Thms
public import Silmaril.Wasm.Wax.Full.Relocate.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamF32ModuleParse

/-! # The `f32` constant module reads back through production render, lex and parse

For every `b : BitVec 32`, the decompiled `f32` literal is `(±mag : f32)`, where `±mag` is the
production sign and magnitude of `b` (`floatNeg 8 23`, `floatMag 8 23`).

* `exprF32Lit`: `Task.exprF32Lit b` holds. Wherever the literal window is followed by `;`,
  production `expr ts (n + 8) 0 false` consumes it exactly, for every `n`, at any cursor and
  suffix. It returns `Convert.floatLit .f32 b` up to locations. Three steps compose:
  * the signed float before `:` (`expr_float_signed_colon`), with #8735's `:` tail-stop;
  * #8735's generic parenthesized ascription (`CTreeParse.expr_ascribed`);
  * `reloc_f32`.
* `parseTokens_constF32` (token level): any token array with the `f32` constant module's kinds,
  at any locations, parses with production `parseTokens` to
  `constModuleAst .f32 (Convert.floatLit .f32 b)`, up to locations.
* `parseString_render_constF32` (text level): production `Render.render`, then production
  `parseString`, gives that AST back up to locations. Lexing is the proved `renderLex_constF32`.
* `sourcePrefix_constF32`: so the production source prefix `RoundTrip.sourcePrefix` of
  `constF32 b` (decompile, render, parse) is that AST, up to locations. `_sameUpToLoc` restates
  it with `SameUpToLoc`.

There are no hypotheses on `b`, and no fuel or size side conditions at module level. The `f32`
body enters the module skeleton through `parseTokens_constBody_from` with minimum fuel `d = 4`;
the negative literal needs `expr` fuel 6.

Scope: parse-back of the source text, up to locations. No lowering or elaboration claim, and
nothing about `i64`.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt

/-- **The `f32` ascribed literal parses**, for every bit pattern. -/
theorem exprF32Lit (b : BitVec 32) : Task.exprF32Lit b :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32ModuleParse.exprF32Lit b

/-- **Token level**: the `f32` constant module's tokens parse back, at any locations. -/
theorem parseTokens_constF32 {ts : Array LToken} (b : BitVec 32)
    (h : ts.toList.map (·.tok) = constModKinds "f32"
      (f32LitKinds (floatNeg 8 23 b.toNat) (floatMag 8 23 b.toNat))) :
    ∃ p, parseTokens ts = .ok p ∧
      relocModule Loc.dummy p = constModuleAst .f32 (Convert.floatLit .f32 b) :=
  parseTokens_constF32_of b (exprF32Lit b) h

/-- **Text level**: render, then `parseString`, of the decompiled `f32` constant module. -/
theorem parseString_render_constF32 (b : BitVec 32) :
    ∃ s p, Render.render (constModuleAst .f32 (Convert.floatLit .f32 b)) = .ok s ∧
      parseString s = .ok p ∧
      relocModule Loc.dummy p = constModuleAst .f32 (Convert.floatLit .f32 b) :=
  parseString_render_constF32_of b (exprF32Lit b)

/-- **Source prefix**: decompile, render and parse `f32.const b`, up to locations. -/
theorem sourcePrefix_constF32 (b : BitVec 32) :
    (RoundTrip.sourcePrefix (constF32 b)).map (relocModule Loc.dummy) =
      .ok (constModuleAst .f32 (Convert.floatLit .f32 b)) :=
  sourcePrefix_constF32_of b (exprF32Lit b)

/-- The source prefix, with `SameUpToLoc`. -/
theorem sourcePrefix_constF32_sameUpToLoc (b : BitVec 32) :
    ∃ p, RoundTrip.sourcePrefix (constF32 b) = .ok p ∧
      SameUpToLoc p (constModuleAst .f32 (Convert.floatLit .f32 b)) := by
  obtain ⟨s, p, hr, hp, hrel⟩ := parseString_render_constF32 b
  refine ⟨p, RoundTrip.sourcePrefix_of_stages _ _ _ _ (decompile_constF32 b) hr hp, ?_⟩
  exact (sameUpToLoc_iff Loc.dummy).mpr (by rw [← hrel, relocModule_relocModule])

end Silmaril.Wasm.Wax.Full.Decompile.Param
