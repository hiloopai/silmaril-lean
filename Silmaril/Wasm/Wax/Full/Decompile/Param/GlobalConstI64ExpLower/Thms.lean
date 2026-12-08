module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstI64ExpLower.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Literal.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamGlobalConstI64ExpLower

@[expose] public section

/-! # Production lowering and resolve of the located exported `i64` constant-global module

For every `b : BitVec 64`, every name `n` and all locations `ls`, `gl`, `el`:

* `lowerModule_gConstI64ExpAstAt`: production `Lower.lowerModule` returns
  `gConstI64ExpLowered n (intSpelling b)`, whose global field exports `n`. The premise
  `n ≠ "run"` is production's module check: it rejects duplicate export names
  (`checkModule.dup` over `[n, "run"]`). The initializer's checked elaboration covers both the
  `.number` and the `.largeInt` literal (magnitude above `0xFFFFFFFF`);
* `resolveToCore_gConstI64ExpLowered_intSpelling`: production `resolveToCore` gives
  `gConstI64Exp b (some n)`, with the global export before `"run"`. No premise;
* `gConstI64Exp_compileCore_located`: their composition, `RoundTrip.compileCore`.

The lowering is the production driver itself. The proof unfolds its internal dispatch fuel, so
the caller supplies no fuel or depth hypothesis. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **Production lowering** of the located module. -/
theorem lowerModule_gConstI64ExpAstAt (b : BitVec 64) (n : String) (ls : ConstLocs)
    (gl : GReadLocs) (el : ExpLocs) (hn : n ≠ "run") :
    Lower.lowerModule (gConstI64ExpAstAt b n ls gl el) =
      .ok (gConstI64ExpLowered n (Decompile.Literal.intSpelling b)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstI64ExpLower.lowerModule_g b n ls gl el hn

/-- **Production resolve** of the lowered module. -/
theorem resolveToCore_gConstI64ExpLowered_intSpelling (b : BitVec 64) (n : String) :
    resolveToCore (gConstI64ExpLowered n (Decompile.Literal.intSpelling b)) =
      .ok (gConstI64Exp b (some n)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstI64ExpLower.resolveToCore_intSpelling b n

/-- Production compile of the parsed located module is the original module. -/
theorem gConstI64Exp_compileCore_located (b : BitVec 64) (n : String) (ls : ConstLocs)
    (gl : GReadLocs) (el : ExpLocs) (hn : n ≠ "run") :
    RoundTrip.compileCore (gConstI64ExpAstAt b n ls gl el) = .ok (gConstI64Exp b (some n)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstI64ExpLower.compileCore_located b n ls gl el hn

end Silmaril.Wasm.Wax.Full.Decompile.Param
