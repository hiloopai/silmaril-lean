module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstExpLower.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Literal.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamGlobalConstExpLower

@[expose] public section

/-! # Production lowering and resolve of the located exported constant-global module

For every `b : BitVec 32`, every name `n` and all locations `ls`, `gl`, `el`:

* `lowerModule_gConstExpAstAt`: production `Lower.lowerModule` returns
  `gConstExpLowered n (intSpelling b)`, whose global field exports `n`. The premise
  `n ≠ "run"` is production's module check: it rejects duplicate export names
  (`checkModule.dup` over `[n, "run"]`);
* `resolveToCore_gConstExpLowered_intSpelling`: production `resolveToCore` gives
  `gConstI32Exp b (some n)`, with the global export before `"run"`. No premise;
* `gConstI32Exp_compileCore_located`: their composition, `RoundTrip.compileCore`.

The lowering is the production driver itself. The proof unfolds its internal dispatch fuel, so
the caller supplies no fuel or depth hypothesis. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **Production lowering** of the located module. -/
theorem lowerModule_gConstExpAstAt (b : BitVec 32) (n : String) (ls : ConstLocs)
    (gl : GReadLocs) (el : ExpLocs) (hn : n ≠ "run") :
    Lower.lowerModule (gConstExpAstAt b n ls gl el) =
      .ok (gConstExpLowered n (Decompile.Literal.intSpelling b)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstExpLower.lowerModule_g b n ls gl el hn

/-- **Production resolve** of the lowered module. -/
theorem resolveToCore_gConstExpLowered_intSpelling (b : BitVec 32) (n : String) :
    resolveToCore (gConstExpLowered n (Decompile.Literal.intSpelling b)) =
      .ok (gConstI32Exp b (some n)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstExpLower.resolveToCore_intSpelling b n

/-- Production compile of the parsed located module is the original module. -/
theorem gConstI32Exp_compileCore_located (b : BitVec 32) (n : String) (ls : ConstLocs)
    (gl : GReadLocs) (el : ExpLocs) (hn : n ≠ "run") :
    RoundTrip.compileCore (gConstExpAstAt b n ls gl el) = .ok (gConstI32Exp b (some n)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstExpLower.compileCore_located b n ls gl el hn

end Silmaril.Wasm.Wax.Full.Decompile.Param
