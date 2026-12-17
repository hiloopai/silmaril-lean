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

/-- Exported i32 step for any generated binding and either mutability. -/
theorem lowerLocatedRec_namedExportI32 (x : String) (m : Bool) (b : BitVec 32) (n : String)
    (lf lx lo lop li lv la : Loc) (st : Lower.FieldState) (C : Lower.FieldCtx)
    (fr : List (String × String × Bool)) (cd : Bool)
    (hcfg : C.cfg = Elab.configWith fr cd) (hforms : C.opts.collectForms = false) :
    Lower.lowerLocatedRec ⟨.global ⟨x, lx⟩ m (some .i32) (intLitAt b lo lop li)
        [exportNameAt n lv la], lf⟩ st C =
      .ok { st with
        env := { st.env with globals := st.env.globals ++ [(x, m, .i32)] }
        defined := st.defined ++ [((x, m, .i32), C.path)]
        out := st.out ++ [.global (some x) ⟨m, .i32⟩ [.const (.i32 (Literal.intSpelling b))] [n]]
        prov := st.prov ++ [.leaf C.run] } :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstExpLower.namedStep x m b n lf lx lo lop li lv la
    st C fr cd hcfg hforms

/-- Production's exported constant step with arbitrary preceding fields and parser spans. -/
theorem lowerLocatedRec_exportI32 (b : BitVec 32) (n : String) (lf lx lo lop li lv la : Loc)
    (st : Lower.FieldState) (C : Lower.FieldCtx) (fr : List (String × String × Bool)) (cd : Bool)
    (hcfg : C.cfg = Elab.configWith fr cd) (hforms : C.opts.collectForms = false) :
    Lower.lowerLocatedRec ⟨.global ⟨"g_0", lx⟩ false (some .i32) (intLitAt b lo lop li)
        [exportNameAt n lv la], lf⟩ st C =
      .ok { st with
        env := { st.env with globals := st.env.globals ++ [("g_0", false, .i32)] }
        defined := st.defined ++ [(("g_0", false, .i32), C.path)]
        out := st.out ++ [gConstExpGlobalField n (Decompile.Literal.intSpelling b)]
        prov := st.prov ++ [.leaf C.run] } :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstExpLower.globalStep b n
    { ConstLocs.dummy with lo, lop, li } { GReadLocs.dummy with gField := lf, gId := lx }
    ⟨lv, la⟩ st C fr cd hcfg hforms

end Silmaril.Wasm.Wax.Full.Decompile.Param
