module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Thms
public import Silmaril.Wasm.Wax.Full.Relocate.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFloatModuleParse

/-! # The `f64` constant module reads back through production render, lex and parse

For every `b : BitVec 64`, `constF64 b` is the module exporting `run : () -> f64` that returns
`f64.const b`. Its decompiled AST is `constModuleAst .f64 (Convert.floatLit .f64 b)`:
```
type t_0 = fn() -> f64;
#[export = "run"]
fn f_0: t_0() -> f64 {
    ±mag;
}
```
where `±mag` is the production sign and magnitude of `b` (`floatNeg 11 52`, `floatMag 11 52`).

* `parseTokens_constF64` (token level): any token array with this module's kinds
  (`constModKinds "f64" (floatSignedKinds …)`, at any locations) parses with production
  `parseTokens` to that AST, up to locations (`relocModule Loc.dummy`).
* `parseString_render_constF64` (text level): production `Render.render` prints the AST, and
  production `parseString` (UTF-8 decode, `lex`, `parseTokens`) reads the text back to it, up to
  locations. Lexing is the proved `LexInt.renderLex_constF64`, not a hypothesis.
* `sourcePrefix_constF64`: with the proved `decompile_constF64`, the production source prefix
  `RoundTrip.sourcePrefix` (decompile, render, parse) of `constF64 b` is that AST, up to
  locations.

There are no hypotheses on `b`, and no fuel or size side conditions: `parseTokens` runs with its
own fuel. `sourcePrefix_constF64_sameUpToLoc` restates the last theorem with `SameUpToLoc`.

Scope: this is parse-back of the source text, up to locations. It does not cover lowering or
elaboration of the parsed module back to Wasm. The float literal's bits through the resolver are
a separate fact (`Param.floatBits_decompiled`), not an elaboration theorem. `f32` (ascribed
literal) and `i64` (ascribed integer) are not covered: their `:` cursor step is a separate task.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt

/-- **Token level**: the `f64` constant module's tokens parse back, at any locations. -/
theorem parseTokens_constF64 {ts : Array LToken} (b : BitVec 64)
    (h : ts.toList.map (·.tok) = constModKinds "f64"
      (floatSignedKinds (floatNeg 11 52 b.toNat) (floatMag 11 52 b.toNat))) :
    ∃ p, parseTokens ts = .ok p ∧
      relocModule Loc.dummy p = constModuleAst .f64 (Convert.floatLit .f64 b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FloatModuleParse.parseTokens_constF64 b h

/-- **Text level**: render, then `parseString`, of the decompiled `f64` constant module. -/
theorem parseString_render_constF64 (b : BitVec 64) :
    ∃ s p, Render.render (constModuleAst .f64 (Convert.floatLit .f64 b)) = .ok s ∧
      parseString s = .ok p ∧
      relocModule Loc.dummy p = constModuleAst .f64 (Convert.floatLit .f64 b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FloatModuleParse.parseString_render_constF64 b

/-- **Source prefix**: decompile, render and parse `f64.const b`, up to locations. -/
theorem sourcePrefix_constF64 (b : BitVec 64) :
    (RoundTrip.sourcePrefix (constF64 b)).map (relocModule Loc.dummy) =
      .ok (constModuleAst .f64 (Convert.floatLit .f64 b)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FloatModuleParse.sourcePrefix_constF64 b

/-- The source prefix, with `SameUpToLoc`. -/
theorem sourcePrefix_constF64_sameUpToLoc (b : BitVec 64) :
    ∃ p, RoundTrip.sourcePrefix (constF64 b) = .ok p ∧
      SameUpToLoc p (constModuleAst .f64 (Convert.floatLit .f64 b)) := by
  obtain ⟨s, p, hr, hp, hrel⟩ := parseString_render_constF64 b
  refine ⟨p, RoundTrip.sourcePrefix_of_stages _ _ _ _ (decompile_constF64 b) hr hp, ?_⟩
  exact (sameUpToLoc_iff Loc.dummy).mpr (by rw [← hrel, relocModule_relocModule])

end Silmaril.Wasm.Wax.Full.Decompile.Param
