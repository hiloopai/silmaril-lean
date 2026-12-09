module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstWitness.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstElabFrame.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstWitnessSeqSingle.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstWitnessNegDispatch.Thms

set_option maxHeartbeats 1000000

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem constElabWitnessAt_holds (b : BitVec 32) (lf lo lop li : Loc) :
    ConstElabWitnessAt b lf lo lop li := by
  by_cases hneg : b.toInt < 0
  · obtain ⟨s2, hseq, hstore, hreach, hlabels⟩ :=
      neg_intLit_seq_single (constFieldCtx b).cfg b lo lop li {} {} constEnv
        constElabSeqState hneg (by rfl) (by rfl)
    let s := toString (-b.toInt).toNat
    let j : TypedInstr := .mk (.unOp ⟨.neg, lop⟩
        (.mk (.int s) ⟨#[1], li⟩ {})) ⟨#[1], lo⟩ {}
    have hsize : constElabSeqState.store.nodes.size = 1 := rfl
    have hseq' : ((seqWith (elabWith (constFieldCtx b).cfg)
        [intLitAt b lo lop li]
        (some (⟨.i32, none⟩, elabCheckedWith (constFieldCtx b).cfg))).run constEnv).run
        constElabSeqState = .ok (([j], #[1], true), s2) := by
      simp only [intLitAt, hneg, ↓reduceIte]
      simpa only [j, s, hsize] using hseq
    have hj : j.info.cells = #[1] := by rfl
    have hs : s2.store = constNumberStore := by
      rw [hstore]
      exact constElabSeqState_store_push
    have hw := elabFuncWith_i32_single (constFieldCtx b).cfg constEnv lf
      (intLitAt b lo lop li) j s2 hseq' hj hs hlabels
    refine ⟨⟨.neg, lop⟩, ⟨#[1], lo⟩, ⟨#[1], li⟩, {}, {}, constI32Store, ?_, ?_, ?_, ?_⟩
    · simpa [typedIntLit, typedIntLeaf, hneg, j, s] using hw
    · rfl
    · rfl
    · apply valType_constI32Store
        { remap := (constFieldCtx b).info.remap,
          structFields := (constFieldCtx b).info.structFields }
      simp [typedIntLeaf, hneg, Instr.info]
  · have hnonneg : 0 ≤ b.toInt := by omega
    have hnot : ¬ b.toInt < 0 := by omega
    let s := toString b.toInt.toNat
    let j : TypedInstr := .mk (.int s) ⟨#[1], lo⟩ {}
    obtain ⟨s2, hseq, hstore, hreach, hlabels⟩ :=
      seq_single_number_labels (constFieldCtx b).cfg s lo {} constEnv constElabSeqState
        (by
          apply Silmaril.Wasm.Wax.Full.Decompile.Literal.intType_toString_of_le_i32
          have hb := BitVec.toInt_le (x := b)
          omega)
        (by rfl) (by rfl)
    have hsize : constElabSeqState.store.nodes.size = 1 := rfl
    have hseq' : ((seqWith (elabWith (constFieldCtx b).cfg)
        [intLitAt b lo lop li]
        (some (⟨.i32, none⟩, elabCheckedWith (constFieldCtx b).cfg))).run constEnv).run
        constElabSeqState = .ok (([j], #[1], true), s2) := by
      simp only [intLitAt, hnot, ↓reduceIte]
      simpa only [j, s, hsize] using hseq
    have hj : j.info.cells = #[1] := by rfl
    have hs : s2.store = constNumberStore := by
      rw [hstore]
      exact constElabSeqState_store_push
    have hw := elabFuncWith_i32_single (constFieldCtx b).cfg constEnv lf
      (intLitAt b lo lop li) j s2 hseq' hj hs hlabels
    refine ⟨⟨.neg, lop⟩, ⟨#[1], lo⟩, ⟨#[1], li⟩, {}, {}, constI32Store, ?_, ?_, ?_, ?_⟩
    · simpa [typedIntLit, typedIntLeaf, hnot, j, s] using hw
    · rfl
    · rfl
    · apply valType_constI32Store
        { remap := (constFieldCtx b).info.remap,
          structFields := (constFieldCtx b).info.structFields }
      simp [typedIntLeaf, hnot, Instr.info]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param
