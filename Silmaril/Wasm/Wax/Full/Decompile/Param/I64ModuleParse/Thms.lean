module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstModuleParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Thms
public import Silmaril.Wasm.Wax.Full.LexInt.NumModule.Thms
public import Silmaril.Wasm.Wax.Full.Relocate.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamI64ModuleParse

/-! # The `i64` constant module reads back through production render, lex and parse

For every `b : BitVec 64`, `constI64 b` is the module exporting `run : () -> i64` that returns
`i64.const b`. Its decompiled AST is `constModuleAst .i64 (Convert.intLit .i64 b)`:
```
type t_0 = fn() -> i64;
#[export = "run"]
fn f_0: t_0() -> i64 {
    (±n : i64);
}
```
where `±n` is the signed decimal value of `b`.

* `parseTokens_constI64` (token level): any token array with this module's kinds
  (`constModKinds "i64" (leafKinds .i64 0 b)`, the lexer's kinds, at any locations) parses with
  production `parseTokens` to that AST, up to locations (`relocModule Loc.dummy`).
* `parseString_render_constI64` (text level): production `Render.render` prints the AST, and
  production `parseString` reads the text back to it, up to locations. Lexing is the proved
  `LexInt.renderLex_constI64`, not a hypothesis.
* `sourcePrefix_constI64`: with the proved `decompile_constI64`, the production source prefix
  `RoundTrip.sourcePrefix` (decompile, render, parse) of `constI64 b` is that AST, up to
  locations.

There are no hypotheses on `b`. The body parser obligation is `CTreeParse.expr_i64_lit` (fuel
`n + 6`), discharged through the minimum-fuel hook `parseTokens_constBody_from` with `d = 2`.

Scope: parse-back of the source text, up to locations. Lowering or elaboration of the parsed
module back to Wasm is not covered.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt

/-- **Token level**: the `i64` constant module's tokens parse back, at any locations. -/
theorem parseTokens_constI64 {ts : Array LToken} (b : BitVec 64)
    (h : ts.toList.map (·.tok) = constModKinds "i64" (leafKinds .i64 0 b)) :
    ∃ p, parseTokens ts = .ok p ∧
      relocModule Loc.dummy p = constModuleAst .i64 (Convert.intLit .i64 b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.I64ModuleParse.parseTokens_constI64 b h

/-- **Text level**: render, then production `parseString`, reads the AST back. -/
theorem parseString_render_constI64 (b : BitVec 64) :
    ∃ s p, Render.render (constModuleAst .i64 (Convert.intLit .i64 b)) = .ok s ∧
      parseString s = .ok p ∧
      relocModule Loc.dummy p = constModuleAst .i64 (Convert.intLit .i64 b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.I64ModuleParse.parseString_render_constI64 b

/-- **Source prefix**: decompile, render and parse `i64.const b`, up to locations. -/
theorem sourcePrefix_constI64 (b : BitVec 64) :
    (RoundTrip.sourcePrefix (constI64 b)).map (relocModule Loc.dummy) =
      .ok (constModuleAst .i64 (Convert.intLit .i64 b)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.I64ModuleParse.sourcePrefix_constI64 b

/-- The source prefix, with `SameUpToLoc`. -/
theorem sourcePrefix_constI64_sameUpToLoc (b : BitVec 64) :
    ∃ p, RoundTrip.sourcePrefix (constI64 b) = .ok p ∧
      SameUpToLoc p (constModuleAst .i64 (Convert.intLit .i64 b)) := by
  obtain ⟨s, p, hr, hp, hrel⟩ := parseString_render_constI64 b
  refine ⟨p, RoundTrip.sourcePrefix_of_stages _ _ _ _ (decompile_constI64 b) hr hp, ?_⟩
  exact (sameUpToLoc_iff Loc.dummy).mpr (by rw [← hrel, relocModule_relocModule])

end Silmaril.Wasm.Wax.Full.Decompile.Param
