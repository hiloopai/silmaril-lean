module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstExp.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwBytes.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.BytesGrammar.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Thms
public import Silmaril.Wasm.Wax.Full.Parse.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamGlobalConstExp
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamGlobalConstExpSource

@[expose] public section

/-! # The constant-global module with its global exported: decompile to located source

`gConstI32Exp b (some n)` is `gConstI32 b` with the export `n ↦ global 0` placed before
`"run" ↦ func 0`. For every `b` and every name `n ≠ "run"`:

* `decompile_gConstI32Exp`: production `Convert.decompile` gives `gConstExpAst b n`, whose
  global field carries `#[export = n]`;
* `render_gConstExpAst`: production `Render.render` gives `gConstExpText b n`. The name is
  rendered by `Render.stringLit` on its UTF-8 bytes, so quotes and non-ASCII are escaped;
* `parseString_gConstExpText`: production `parseString` returns the located template
  `gConstExpAstAt b n ls gl el` for some locations;
* `sourcePrefix_gConstI32Exp_located`: the composition, `RoundTrip.sourcePrefix`.

**Premises.** `n ≠ "run"` is required by validation (export names are distinct). It is the
only premise of decompile; render and parse need none. Encoder success
(`gConstI32Exp_some_encode_ok`) is proved under the **sufficient** bound `L + 14 < 2 ^ 32` on
the name's UTF-8 size `L`. The exact requirement is `L < 2 ^ 32` and `L + |encU L| + 9 < 2 ^ 32`,
because the encoder writes `L` and the export section's length as `u32`s; the stated bound
implies both through `encU_length_le_five`. Necessity of the stated bound is not proved.

**Export order.** Only the order `[n ↦ global 0, "run" ↦ func 0]` is covered. Production
decompile rejects a module whose export section lists `"run"` first. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **Production decompile** of the exported constant-global module. -/
theorem decompile_gConstI32Exp (b : BitVec 32) (n : String) (hn : n ≠ "run") :
    Convert.decompile (gConstI32Exp b (some n)) = .ok (gConstExpAst b n) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstExp.decompile_gConstExp b n hn

/-- The module is valid, as production's input stage accepts it. -/
theorem gConstI32Exp_valid (b : BitVec 32) (n : String) (hn : n ≠ "run") :
    Validation.ModuleValid (gConstI32Exp b (some n)) :=
  valid_of_decompile (decompile_gConstI32Exp b n hn)

theorem gConstI32Exp_withinLocalsLimit (b : BitVec 32) (exp : Option String) :
    Silmaril.Wasm.Binary.Core.WithinLocalsLimit (gConstI32Exp b exp) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstExp.withinLocalsLimit b exp

/-- **Encoder success** under the sufficient bound `L + 14 < 2 ^ 32` on the name's UTF-8 size
`L`. -/
theorem gConstI32Exp_some_encode_ok (b : BitVec 32) (n : String)
    (hsz : n.toUTF8.data.toList.length + 14 < 2 ^ 32) :
    ∃ bs, Silmaril.Wasm.Binaryen.Exe.encodeModule? (gConstI32Exp b (some n)) = .ok bs :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstExp.encodeModule_ok b n hsz

/-- **Production render** of the decompiled AST. -/
theorem render_gConstExpAst (b : BitVec 32) (n : String) :
    Render.render (gConstExpAst b n) = .ok (gConstExpText b n) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstExpSource.render_gConstExpAst b n

/-- **Production parse** of the rendered text is the located template. -/
theorem parseString_gConstExpText (b : BitVec 32) (n : String) :
    ∃ ls gl el, parseString (gConstExpText b n) = .ok (gConstExpAstAt b n ls gl el) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstExpSource.parse_located b n

/-- The source half of the round trip: decompile, render and parse. -/
theorem sourcePrefix_gConstI32Exp_located (b : BitVec 32) (n : String) (hn : n ≠ "run") :
    ∃ ls gl el, RoundTrip.sourcePrefix (gConstI32Exp b (some n)) =
      .ok (gConstExpAstAt b n ls gl el) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstExpSource.sourcePrefix_located b n hn

end Silmaril.Wasm.Wax.Full.Decompile.Param
