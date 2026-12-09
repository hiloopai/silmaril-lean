module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstI64Exp.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwBytes.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.BytesGrammar.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Thms
public import Silmaril.Wasm.Wax.Full.Parse.Defs
public import Silmaril.Wasm.Binaryen.Exe.EncodeExportsDefs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamGlobalConstI64Exp
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamGlobalConstI64ExpSource

@[expose] public section

/-! # The `i64` constant-global module with its global exported: decompile to located source

`gConstI64Exp b (some n)` is `gConstI64 b` with the export `n ↦ global 0` placed before
`"run" ↦ func 0`. For every `b : BitVec 64` (both signs, the signed minimum and maximum
included) and every name `n ≠ "run"`:

* `decompile_gConstI64Exp`: production `Convert.decompile` gives `gConstI64ExpAst b n`, whose
  global field carries `#[export = n]`;
* `render_gConstI64ExpAst`: production `Render.render` gives `gConstI64ExpText b n`. The name is
  rendered by `Render.stringLit` on its UTF-8 bytes, so quotes and non-ASCII are escaped;
* `parseString_gConstI64ExpText`: production `parseString` returns the located template
  `gConstI64ExpAstAt b n ls gl el` for some locations. The lexer step is
  `LexInt.lex_gConstI64ExpText`;
* `sourcePrefix_gConstI64Exp_located`: the composition, `RoundTrip.sourcePrefix`;
* `gConstI64Exp_some_encode_ok_iff`: the production encoder succeeds **iff**
  `L < 2 ^ 32 ∧ L + |encU L| + 9 < 2 ^ 32` for the name's UTF-8 size `L`. This is the **exact**
  condition: the encoder writes `L` and the export section's byte length `L + |encU L| + 9` as
  `u32`s, and every other section is fixed. Sufficiency uses the merged generic export-section
  lemmas (`EncodeExportsThms`); necessity is `exports_of_encodeModuleWith`.

**Premises.** `n ≠ "run"` is required by validation (export names are distinct). It is the only
premise of decompile; render and parse need none.

**Export order.** Only the order `[n ↦ global 0, "run" ↦ func 0]` is covered. Production
decompile rejects a module whose export section lists `"run"` first. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **Production decompile** of the exported `i64` constant-global module. -/
theorem decompile_gConstI64Exp (b : BitVec 64) (n : String) (hn : n ≠ "run") :
    Convert.decompile (gConstI64Exp b (some n)) = .ok (gConstI64ExpAst b n) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstI64Exp.decompile_gConstI64Exp b n hn

/-- The module is valid, as production's input stage accepts it. -/
theorem gConstI64Exp_valid (b : BitVec 64) (n : String) (hn : n ≠ "run") :
    Validation.ModuleValid (gConstI64Exp b (some n)) :=
  valid_of_decompile (decompile_gConstI64Exp b n hn)

theorem gConstI64Exp_withinLocalsLimit (b : BitVec 64) (exp : Option String) :
    Silmaril.Wasm.Binary.Core.WithinLocalsLimit (gConstI64Exp b exp) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstI64Exp.withinLocalsLimit b exp

/-- The export vector of the exported module has `L + |encU L| + 9` bytes, `L` the name's
UTF-8 size. -/
theorem gConstI64Exp_exportVecBytes_length (b : BitVec 64) (n : String) :
    (Silmaril.Wasm.Binaryen.Exe.exportVecBytes (gConstI64Exp b (some n)).exports).length =
      n.utf8ByteSize + (Silmaril.Wasm.Binaryen.Exe.encU n.utf8ByteSize).length + 9 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstI64Exp.exportVecBytes_length_eq b n

/-- **Encoder success, exact condition**: the production encoder succeeds on the exported
module iff the name's UTF-8 size `L` and the export section's byte length `L + |encU L| + 9`
both fit in `u32`. -/
theorem gConstI64Exp_some_encode_ok_iff (b : BitVec 64) (n : String) :
    (∃ bs, Silmaril.Wasm.Binaryen.Exe.encodeModule? (gConstI64Exp b (some n)) = .ok bs) ↔
      n.utf8ByteSize < 2 ^ 32 ∧
        n.utf8ByteSize + (Silmaril.Wasm.Binaryen.Exe.encU n.utf8ByteSize).length + 9 < 2 ^ 32 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstI64Exp.encodeModule_ok_iff b n

/-- **Production render** of the decompiled AST. -/
theorem render_gConstI64ExpAst (b : BitVec 64) (n : String) :
    Render.render (gConstI64ExpAst b n) = .ok (gConstI64ExpText b n) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstI64ExpSource.render_gConstI64ExpAst b n

/-- **The parser boundary**: the production parser on the template's token stream returns a
module `SameUpToLoc` the decompiled AST. -/
theorem parseTokens_gConstI64ExpToks (b : BitVec 64) (n : String) :
    ∃ p, parseTokens (gConstI64ExpToks n (decide (b.toInt < 0)) (toString b.toInt.natAbs)) =
      .ok p ∧ SameUpToLoc p (gConstI64ExpAst b n) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstI64ExpSource.parse_gConstI64Exp b n

/-- At `Loc.dummy` everywhere, the located template is the decompiled AST. -/
theorem gConstI64ExpAstAt_dummy (b : BitVec 64) (n : String) :
    gConstI64ExpAstAt b n .dummy .dummy .dummy = gConstI64ExpAst b n :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstI64ExpSource.gConstI64ExpAstAt_dummy b n

/-- Every module `SameUpToLoc` the decompiled AST is the located template. -/
theorem gConstI64ExpAstAt_of_sameUpToLoc (b : BitVec 64) (n : String) {p : Module Loc}
    (h : SameUpToLoc p (gConstI64ExpAst b n)) : ∃ ls gl el, p = gConstI64ExpAstAt b n ls gl el :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstI64ExpSource.gConstI64ExpAstAt_of_sameUpToLoc
    b n h

/-- **Production parse** of the rendered text is the located template. -/
theorem parseString_gConstI64ExpText (b : BitVec 64) (n : String) :
    ∃ ls gl el, parseString (gConstI64ExpText b n) = .ok (gConstI64ExpAstAt b n ls gl el) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstI64ExpSource.parse_located b n

/-- The source half of the round trip: decompile, render and parse. -/
theorem sourcePrefix_gConstI64Exp_located (b : BitVec 64) (n : String) (hn : n ≠ "run") :
    ∃ ls gl el, RoundTrip.sourcePrefix (gConstI64Exp b (some n)) =
      .ok (gConstI64ExpAstAt b n ls gl el) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstI64ExpSource.sourcePrefix_located b n hn

end Silmaril.Wasm.Wax.Full.Decompile.Param
