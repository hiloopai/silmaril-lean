module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerConstOut.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerPost.Thms

@[expose] public section

/-! # Proofs: `lowerFuncWith` on the constant template's function, parameterized by its body -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

theorem index_t0 (b : BitVec 32) :
    Lower.index (constFieldCtx b).info.remap (Located.noLoc "t_0") = .id "t_0" := by
  simp [Lower.index, constFieldCtx, Lower.Reuse.remap, Located.noLoc]

theorem funcType_i32 (b : BitVec 32) :
    Lower.funcType (constFieldCtx b).info.remap ⟨[], [.i32]⟩ = ⟨#[], #[.i32]⟩ := by
  with_unfolding_all rfl

theorem exports_exportRun : Lower.exports "f_0" [exportRun] = .ok ["run"] := by
  with_unfolding_all rfl

theorem compilationPriority_exportRun : Lower.compilationPriority [exportRun] = none := by
  with_unfolding_all rfl

theorem lowerFuncWith_const (b : BitVec 32) (typed : List TypedInstr) (store : Elab.Store)
    (code : List (List Target.TInstr)) (st : Lower.LState)
    (hB : ((typed.mapM (Lower.lowerWith (constFieldCtx b).lanes)).run
        ⟨store, { remap := (constFieldCtx b).info.remap,
                  structFields := (constFieldCtx b).info.structFields }⟩).run
        { retLabel := none, labels := [] } = .ok (code, st)) :
    Lower.lowerFuncWith (constFieldCtx b).lanes
      ⟨store, { remap := (constFieldCtx b).info.remap,
                structFields := (constFieldCtx b).info.structFields }⟩
      (Located.noLoc "f_0") (some (Located.noLoc "t_0")) (some ⟨[], [.i32]⟩) typed [exportRun] none =
    .ok (.func (some "f_0") (some (.id "t_0"), some ⟨#[], #[.i32]⟩) st.allocated.reverse
      code.flatten ["run"] none) := by
  unfold Lower.lowerFuncWith
  simp only [bind, Except.bind]
  simp only [Option.map_some, Option.getD_some, Option.map_none, List.foldl_nil, Option.toList]
  erw [hB]
  simp only [index_t0, funcType_i32, compilationPriority_exportRun]
  simp only [Located.noLoc, exports_exportRun]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param
