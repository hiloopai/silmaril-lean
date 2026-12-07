module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerI64Out.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerLitI64.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.BytesGrammar.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamPipelineI64

/-! # The production `i64` constant pipeline, from the location-parametric elaboration premise

These compose the merged `i64` pieces on the production entry points, for every `b : BitVec 64`,
the signed minimum included:
* #8936's located parse: `sourcePrefix_constI64_located`;
* #8926 and #8930's located driver and post-pass: `lowerModuleAll_constI64AstAt_of`;
* #8932's resolve and projection: `resolveToCore_constI64Lowered_intSpelling`.

**The only premise** is the production elaboration fact on the located `i64` body, stated
explicitly and publicly. It is exactly the explicit premises of `lowerModuleAll_constI64AstAt_of`,
with no `Task` predicate and no assumed lowering output:
* `Elab.run constI64Env (Elab.elabFuncWith cfg [] [.i64] [i64LitAt b lo lop li lc] lf none)`
  returns `[typedI64Lit b op a ai ac h hi hc]` and a store;
* the `-` operator is `.neg`;
* the hints on the inner node and the cast node are empty;
* the `.int` leaf reads `i64` under the driver's typing.

It is the elaboration lane's to prove (87f27c86).

* `compileCore_constI64AstAt_of`: from the premise at the locations `ls` and `lc`, production
  `RoundTrip.compileCore (constI64AstAt b ls lc)` is `.ok (constI64 b)`.
* `pipeline_constI64_of`: from the premise at every location, production
  `RoundTrip.pipeline (constI64 b) = .ok (constI64 b)`. The pipeline is decompile, render,
  parse, then compile; the parsed module carries the real source locations.
* `decompileBytes_constI64_of_decode`: a thin instance of the generic
  `decompileBytes_of_decode_decompile`. Bytes that the production decoder reads as `constI64 b`
  decompile to the template's AST.

No `i64` encoder theorem is on main, so no encode-side corollary is stated. The round trip is
not claimed closed: the premise is open.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

theorem compileCore_constI64AstAt_of (b : BitVec 64) (ls : ConstLocs) (lc : Loc)
    (hW : ∃ (op : Located UnOp) (a ai ac : Annot) (h hi hc : Hints) (store : Elab.Store),
      Elab.run constI64Env
          (Elab.elabFuncWith (Elab.configWith [("f_0", "t_0", false)] false) [] [.i64]
            [i64LitAt b ls.lo ls.lop ls.li lc] ls.fnField none) =
        .ok ([typedI64Lit b op a ai ac h hi hc], store) ∧
      op.desc = .neg ∧ Lower.Hints.isEmpty h = true ∧ Lower.Hints.isEmpty hc = true ∧
      Typing.valType?
          ⟨store, { remap := (constI64FieldCtx b).info.remap,
                    structFields := (constI64FieldCtx b).info.structFields }⟩
          (typedI64Leaf b a ai h hi) = some .i64) :
    Decompile.RoundTrip.compileCore (constI64AstAt b ls lc) = .ok (constI64 b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.PipelineI64.compileCore_constI64AstAt_of b ls lc hW

theorem pipeline_constI64_of (b : BitVec 64)
    (hW : ∀ lf lo lop li lc : Loc,
      ∃ (op : Located UnOp) (a ai ac : Annot) (h hi hc : Hints) (store : Elab.Store),
        Elab.run constI64Env
            (Elab.elabFuncWith (Elab.configWith [("f_0", "t_0", false)] false) [] [.i64]
              [i64LitAt b lo lop li lc] lf none) =
          .ok ([typedI64Lit b op a ai ac h hi hc], store) ∧
        op.desc = .neg ∧ Lower.Hints.isEmpty h = true ∧ Lower.Hints.isEmpty hc = true ∧
        Typing.valType?
            ⟨store, { remap := (constI64FieldCtx b).info.remap,
                      structFields := (constI64FieldCtx b).info.structFields }⟩
            (typedI64Leaf b a ai h hi) = some .i64) :
    Decompile.RoundTrip.pipeline (constI64 b) = .ok (constI64 b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.PipelineI64.pipeline_constI64_of b hW

theorem decompileBytes_constI64_of_decode {b : BitVec 64} {bytes : ByteArray}
    (hd : Silmaril.Wasm.Binary.Core.Decode.decodeModule bytes = .ok (constI64 b)) :
    Decompile.Convert.decompileBytes bytes =
      .ok (constModuleAst .i64 (Decompile.Convert.intLit .i64 b)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.PipelineI64.decompileBytes_constI64_of_decode hd

end Silmaril.Wasm.Wax.Full.Decompile.Param
