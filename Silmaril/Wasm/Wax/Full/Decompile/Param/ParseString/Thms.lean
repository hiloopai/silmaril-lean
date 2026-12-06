module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Parse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Thms
public import Silmaril.Wasm.Wax.Full.LexInt.ConstToks.Thms
public import Silmaril.Wasm.Wax.Full.Relocate.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamParseString

@[expose] public section

/-! # Decompile → render → `parseString` for the constant template, every literal

This composes two stages that are proved independently:

* the lexer lane's `LexInt.lex_constText`: the production `lex` of `constText b` is
  `LexInt.constToks (decide (b.toInt < 0)) (toString b.toInt.natAbs)`;
* this lane's `parseTokens_constToks`: the production `parseTokens` reads that stream back as
  `constAst b` up to locations.

With `decompile_constI32` and `render_constAst`, the named production source prefix
`RoundTrip.sourcePrefix` (`Convert.decompile`, `Render.render`, `parseString`) of `constI32 b`
returns `constAst b` up to locations, for every `b : BitVec 32`. Lowering is not covered here
(#8417).
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **The production `parseString` reads the rendered template back**, up to locations. -/
theorem parseString_constText (b : BitVec 32) :
    (parseString (constText b)).map (relocModule Loc.dummy) = .ok (constAst b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.parseString_constText b

/-- The same, with `SameUpToLoc`. -/
theorem parseString_constText_sameUpToLoc (b : BitVec 32) :
    ∃ p, parseString (constText b) = .ok p ∧ SameUpToLoc p (constAst b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.parseString_constText_sameUpToLoc b

/-- **The production source prefix** (decompile, render, parse) of `constI32 b`, every literal. -/
theorem sourcePrefix_constI32 (b : BitVec 32) :
    (RoundTrip.sourcePrefix (constI32 b)).map (relocModule Loc.dummy) = .ok (constAst b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.sourcePrefix_constI32 b

end Silmaril.Wasm.Wax.Full.Decompile.Param
