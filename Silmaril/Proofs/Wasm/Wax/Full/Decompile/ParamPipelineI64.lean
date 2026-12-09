module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerI64Out.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ResolveI64.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ParseI64.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.BytesGrammar.Thms

@[expose] public section

/-! # Proofs: the `i64` constant pipeline from the location-parametric elaboration premise -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.PipelineI64

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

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
    RoundTrip.compileCore (constI64AstAt b ls lc) = .ok (constI64 b) := by
  obtain ⟨op, a, ai, ac, h, hi, hc, store, hE, hop, hh, hhc, hT⟩ := hW
  rw [compileCore_eq]
  have hl : Lower.lowerModule (constI64AstAt b ls lc) =
      .ok (constI64Lowered (Literal.intSpelling b)) := by
    unfold Lower.lowerModule Lower.lowerModuleProv
    rw [lowerModuleAll_constI64AstAt_of b ls lc op a ai ac h hi hc store hE hop hh hhc hT]
    rfl
  rw [hl]
  exact resolveToCore_constI64Lowered_intSpelling b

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
    RoundTrip.pipeline (constI64 b) = .ok (constI64 b) := by
  obtain ⟨ls, lc, hp⟩ := sourcePrefix_constI64_located b
  unfold RoundTrip.pipeline
  rw [hp]
  exact compileCore_constI64AstAt_of b ls lc (hW _ _ _ _ _)

theorem decompileBytes_constI64_of_decode {b : BitVec 64} {bytes : ByteArray}
    (hd : Silmaril.Wasm.Binary.Core.Decode.decodeModule bytes = .ok (constI64 b)) :
    Convert.decompileBytes bytes = .ok (constModuleAst .i64 (Convert.intLit .i64 b)) :=
  decompileBytes_of_decode_decompile hd (decompile_constI64 b)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.PipelineI64
