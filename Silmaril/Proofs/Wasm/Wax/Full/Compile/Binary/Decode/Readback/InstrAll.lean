module

public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Readback.InstrControl
public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Readback.InstrNumeric
public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Readback.InstrMemory
public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Readback.InstrSimd

public section

/-! # Instruction readback: every instruction of `Fits.instr` -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode

open Silmaril.Wasm.Wax.Full.Binary.Decode
open Silmaril.Wasm.Wax.Full.Target
open Silmaril.Wasm.Wax.Full.Binary (Enc Out uleb sleb)
open Silmaril.Wasm.Wax.Full

set_option maxHeartbeats 4000000 in
/-- Every non-structured instruction of `Fits.instr` is a leaf: `plainInstr` reads its
immediates back from any cursor (`LeafRB`). -/
theorem rb_leaf_fits : ∀ (i : BInstr), Fits.instr i → structuredInstr i = false → LeafRB i
  | .block .., _, hs | .loop .., _, hs | .if .., _, hs | .tryTable .., _, hs | .try .., _, hs
  | .hinted .., _, hs => by simp [structuredInstr] at hs
  | .resume t cs, hf, _ => rb_resume t cs (by simp only [Fits.instr] at hf; exact hf.1) (by simp only [Fits.instr] at hf; exact hf.2.1) (by simp only [Fits.instr] at hf; exact hf.2.2)
  | .resumeThrow t tag cs, hf, _ => rb_resumeThrow t tag cs (by simp only [Fits.instr] at hf; exact hf.1) (by simp only [Fits.instr] at hf; exact hf.2.1) (by simp only [Fits.instr] at hf; exact hf.2.2.1) (by simp only [Fits.instr] at hf; exact hf.2.2.2)
  | .resumeThrowRef t cs, hf, _ => rb_resumeThrowRef t cs (by simp only [Fits.instr] at hf; exact hf.1) (by simp only [Fits.instr] at hf; exact hf.2.1) (by simp only [Fits.instr] at hf; exact hf.2.2)
  | .brOnCast l r₁ r₂, hf, _ => rb_brOnCast l r₁ r₂ (by simp only [Fits.instr] at hf; exact hf.1) (by simp only [Fits.instr] at hf; exact hf.2.1) (by simp only [Fits.instr] at hf; exact hf.2.2)
  | .brOnCastFail l r₁ r₂, hf, _ => rb_brOnCastFail l r₁ r₂ (by simp only [Fits.instr] at hf; exact hf.1) (by simp only [Fits.instr] at hf; exact hf.2.1) (by simp only [Fits.instr] at hf; exact hf.2.2)
  | .brOnCastDescEq l r₁ r₂, hf, _ => rb_brOnCastDescEq l r₁ r₂ (by simp only [Fits.instr] at hf; exact hf.1) (by simp only [Fits.instr] at hf; exact hf.2.1) (by simp only [Fits.instr] at hf; exact hf.2.2)
  | .brOnCastDescEqFail l r₁ r₂, hf, _ => rb_brOnCastDescEqFail l r₁ r₂ (by simp only [Fits.instr] at hf; exact hf.1) (by simp only [Fits.instr] at hf; exact hf.2.1) (by simp only [Fits.instr] at hf; exact hf.2.2)
  | .select none, hf, _ => rb_instr_leaf _ hf rfl
  | .select (some ts), hf, _ => rb_selectTyped ts (by simp only [Fits.instr] at hf; exact hf.1) (by simp only [Fits.instr] at hf; exact hf.2)
  | .load mem m t, hf, _ => rb_load mem m t (by simp only [Fits.instr] at hf; exact hf)
  | .loadS mem m t w s, hf, _ => rb_loadS mem m t w s (by simp only [Fits.instr] at hf; exact hf.1) (by simp only [Fits.instr] at hf; exact hf.2)
  | .store mem m t, hf, _ => rb_store mem m t (by simp only [Fits.instr] at hf; exact hf)
  | .storeS mem m t w, hf, _ => rb_storeS mem m t w (by simp only [Fits.instr] at hf; exact hf.1) (by simp only [Fits.instr] at hf; exact hf.2)
  | .atomic mem op m, hf, _ => rb_atomic mem op m (by simp only [Fits.instr] at hf; exact hf.1) (by simp only [Fits.instr] at hf; exact hf.2)
  | .atomicFence, _, _ => rb_atomicFence
  | .refNull h, hf, _ => rb_refNull h (by simp only [Fits.instr] at hf; exact hf)
  | .refTest r, hf, _ => rb_refTest r (by simp only [Fits.instr] at hf; exact hf)
  | .refCast r, hf, _ => rb_refCast r (by simp only [Fits.instr] at hf; exact hf)
  | .refCastDescEq r, hf, _ => rb_refCastDescEq r (by simp only [Fits.instr] at hf; exact hf)
  | .const c, _, _ => by
      cases c
      · exact rb_const_i32 _
      · exact rb_const_i64 _
      · exact rb_const_f32 _
      · exact rb_const_f64 _
  | .binOp op, _, _ => rb_binOp op
  | .unOp op, hf, _ => rb_unOp op (by simp only [Fits.instr] at hf; exact hf)
  | .vecConst v, hf, _ => rb_vecConst v (by simp only [Fits.instr] at hf; exact hf)
  | .vecUnOp op, hf, _ => rb_vecUnOp op (by simp only [Fits.instr] at hf; exact hf)
  | .vecBinOp op, hf, _ => rb_vecBinOp op (by simp only [Fits.instr] at hf; exact hf)
  | .vecTest op, hf, _ => rb_vecTest op (by simp only [Fits.instr] at hf; exact hf)
  | .vecShift op, hf, _ => rb_vecShift op (by simp only [Fits.instr] at hf; exact hf)
  | .vecBitmask op, hf, _ => rb_vecBitmask op (by simp only [Fits.instr] at hf; exact hf)
  | .vecTernOp op, hf, _ => rb_vecTernOp op (by simp only [Fits.instr] at hf; exact hf)
  | .vecBitselect, _, _ => rb_vecBitselect
  | .vecLoad mem op m, hf, _ => rb_vecLoad mem op m (by simp only [Fits.instr] at hf; exact hf)
  | .vecStore mem m, hf, _ => rb_vecStore mem m (by simp only [Fits.instr] at hf; exact hf)
  | .vecLoadLane mem w m lane, hf, _ => rb_vecLoadLane mem w m lane (by simp only [Fits.instr] at hf; exact hf.1) (by simp only [Fits.instr] at hf; exact hf.2)
  | .vecStoreLane mem w m lane, hf, _ => rb_vecStoreLane mem w m lane (by simp only [Fits.instr] at hf; exact hf.1) (by simp only [Fits.instr] at hf; exact hf.2)
  | .vecLoadSplat mem w m, hf, _ => rb_vecLoadSplat mem w m (by simp only [Fits.instr] at hf; exact hf)
  | .vecExtract s sg lane, hf, _ => rb_vecExtract s sg lane (by simp only [Fits.instr] at hf; exact hf.1) (by simp only [Fits.instr] at hf; exact hf.2)
  | .vecReplace s lane, hf, _ => rb_vecReplace s lane (by simp only [Fits.instr] at hf; exact hf)
  | .vecSplat s, _, _ => rb_vecSplat s
  | .vecShuffle v, hf, _ => rb_vecShuffle v (by simp only [Fits.instr] at hf; exact hf.1) (by simp only [Fits.instr] at hf; exact hf.2)
  | .unreachable, hf, _ | .nop, hf, _ | .throw _, hf, _ | .throwRef, hf, _ | .contNew _, hf, _ | .contBind _ _, hf, _ | .suspend _, hf, _ | .switch _ _, hf, _ | .br _, hf, _ | .brIf _, hf, _ | .brTable _ _, hf, _ | .brOnNull _, hf, _ | .brOnNonNull _, hf, _ | .return, hf, _ | .call _, hf, _ | .callRef _, hf, _ | .callIndirect _ _, hf, _ | .returnCall _, hf, _ | .returnCallRef _, hf, _ | .returnCallIndirect _ _, hf, _ | .drop, hf, _ | .localGet _, hf, _ | .localSet _, hf, _ | .localTee _, hf, _ | .globalGet _, hf, _ | .globalSet _, hf, _ | .memorySize _, hf, _ | .memoryGrow _, hf, _ | .memoryFill _, hf, _ | .memoryCopy _ _, hf, _ | .memoryInit _ _, hf, _ | .dataDrop _, hf, _ | .tableGet _, hf, _ | .tableSet _, hf, _ | .tableSize _, hf, _ | .tableGrow _, hf, _ | .tableFill _, hf, _ | .tableCopy _ _, hf, _ | .tableInit _ _, hf, _ | .elemDrop _, hf, _ | .refFunc _, hf, _ | .refIsNull, hf, _ | .refAsNonNull, hf, _ | .refEq, hf, _ | .refGetDesc _, hf, _ | .structNew _, hf, _ | .structNewDefault _, hf, _ | .structNewDesc _, hf, _ | .structNewDefaultDesc _, hf, _ | .structGet _ _ _, hf, _ | .structSet _ _, hf, _ | .arrayNew _, hf, _ | .arrayNewDefault _, hf, _ | .arrayNewFixed _ _, hf, _ | .arrayNewData _ _, hf, _ | .arrayNewElem _ _, hf, _ | .arrayGet _ _, hf, _ | .arraySet _, hf, _ | .arrayLen, hf, _ | .arrayFill _, hf, _ | .arrayCopy _ _, hf, _ | .arrayInitData _ _, hf, _ | .arrayInitElem _ _, hf, _ | .refI31, hf, _ | .i31Get _, hf, _ | .add128, hf, _ | .sub128, hf, _ | .mulWide _, hf, _ | .i32WrapI64, hf, _ | .i64ExtendI32 _, hf, _ | .f32DemoteF64, hf, _ | .f64PromoteF32, hf, _ | .externConvertAny, hf, _ | .anyConvertExtern, hf, _ =>
      rb_instr_leaf _ hf rfl

set_option maxHeartbeats 4000000 in
mutual
/-- Instruction readback for every instruction the writer accepts (`Fits.instr`). -/
theorem rb_instr_fits : ∀ (i : BInstr), Fits.instr i → InstrRB i
  | .block _ ty b, hf => by
      obtain ⟨hty, hb⟩ : Fits.blockType ty ∧ Fits.instrs b := hf
      exact rb_block ty b hty (rb_instrs_fits b hb)
  | .loop _ ty b, hf => by
      obtain ⟨hty, hb⟩ : Fits.blockType ty ∧ Fits.instrs b := hf
      exact rb_loop ty b hty (rb_instrs_fits b hb)
  | .if _ ty t e, hf => by
      obtain ⟨hty, ht, he⟩ : Fits.blockType ty ∧ Fits.instrs t ∧ Fits.instrs e := hf
      exact rb_if ty t e hty (rb_instrs_fits t ht) (rb_instrs_fits e he)
  | .tryTable _ ty cs b, hf => by
      obtain ⟨hty, hl, hcs, hb⟩ : Fits.blockType ty ∧ cs.length < 2 ^ 32 ∧
          (∀ c ∈ cs, Fits.catchClause c) ∧ Fits.instrs b := hf
      exact rb_tryTable ty cs b hty hl hcs (rb_instrs_fits b hb)
  | .try _ ty b cs ca, hf => by
      obtain ⟨hty, hb, hcs, hca⟩ : Fits.blockType ty ∧ Fits.instrs b ∧ Fits.handlers cs ∧
          Fits.catchAll ca := hf
      exact rb_try ty b cs ca hty (rb_instrs_fits b hb) (rb_handlers_fits cs hcs)
        (rb_catchAll_fits ca hca)
  | .hinted _ _, hf => by simp [Fits.instr] at hf
  | .resume .., hf | .resumeThrow .., hf | .resumeThrowRef .., hf | .brOnCast .., hf
  | .brOnCastFail .., hf | .brOnCastDescEq .., hf | .brOnCastDescEqFail .., hf | .select .., hf
  | .load .., hf | .loadS .., hf | .store .., hf | .storeS .., hf | .atomic .., hf
  | .atomicFence .., hf | .refNull .., hf | .refTest .., hf | .refCast .., hf
  | .refCastDescEq .., hf | .const .., hf | .binOp .., hf | .unOp .., hf | .vecConst .., hf
  | .vecUnOp .., hf | .vecBinOp .., hf | .vecTest .., hf | .vecShift .., hf | .vecBitmask .., hf
  | .vecTernOp .., hf | .vecBitselect .., hf | .vecLoad .., hf | .vecStore .., hf
  | .vecLoadLane .., hf | .vecStoreLane .., hf | .vecLoadSplat .., hf | .vecExtract .., hf
  | .vecReplace .., hf | .vecSplat .., hf | .vecShuffle .., hf | .unreachable .., hf
  | .nop .., hf | .throw .., hf | .throwRef .., hf | .contNew .., hf | .contBind .., hf
  | .suspend .., hf | .switch .., hf | .br .., hf | .brIf .., hf | .brTable .., hf
  | .brOnNull .., hf | .brOnNonNull .., hf | .return .., hf | .call .., hf | .callRef .., hf
  | .callIndirect .., hf | .returnCall .., hf | .returnCallRef .., hf
  | .returnCallIndirect .., hf | .drop .., hf | .localGet .., hf | .localSet .., hf
  | .localTee .., hf | .globalGet .., hf | .globalSet .., hf | .memorySize .., hf
  | .memoryGrow .., hf | .memoryFill .., hf | .memoryCopy .., hf | .memoryInit .., hf
  | .dataDrop .., hf | .tableGet .., hf | .tableSet .., hf | .tableSize .., hf
  | .tableGrow .., hf | .tableFill .., hf | .tableCopy .., hf | .tableInit .., hf
  | .elemDrop .., hf | .refFunc .., hf | .refIsNull .., hf | .refAsNonNull .., hf | .refEq .., hf
  | .refGetDesc .., hf | .structNew .., hf | .structNewDefault .., hf | .structNewDesc .., hf
  | .structNewDefaultDesc .., hf | .structGet .., hf | .structSet .., hf | .arrayNew .., hf
  | .arrayNewDefault .., hf | .arrayNewFixed .., hf | .arrayNewData .., hf | .arrayNewElem .., hf
  | .arrayGet .., hf | .arraySet .., hf | .arrayLen .., hf | .arrayFill .., hf
  | .arrayCopy .., hf | .arrayInitData .., hf | .arrayInitElem .., hf | .refI31 .., hf
  | .i31Get .., hf | .add128 .., hf | .sub128 .., hf | .mulWide .., hf | .i32WrapI64 .., hf
  | .i64ExtendI32 .., hf | .f32DemoteF64 .., hf | .f64PromoteF32 .., hf
  | .externConvertAny .., hf | .anyConvertExtern .., hf =>
      (rb_leaf_fits _ hf rfl).instrRB
theorem rb_instrs_fits : ∀ (l : List BInstr), Fits.instrs l → ∀ i ∈ l, InstrRB i
  | [], _ => by simp
  | i :: is, hf => fun j hj =>
      have hf' : Fits.instr i ∧ Fits.instrs is := hf
      match List.mem_cons.mp hj with
      | .inl h => h ▸ rb_instr_fits i hf'.1
      | .inr h => rb_instrs_fits is hf'.2 j h
theorem rb_handlers_fits : ∀ (cs : List (Nat × List BInstr)), Fits.handlers cs →
    ∀ p ∈ cs, p.1 < 2 ^ 32 ∧ ∀ i ∈ p.2, InstrRB i
  | [], _ => by simp
  | (t, b) :: cs, hf => fun p hp =>
      have hf' : t < 2 ^ 32 ∧ Fits.instrs b ∧ Fits.handlers cs := hf
      match List.mem_cons.mp hp with
      | .inl h => h ▸ ⟨hf'.1, rb_instrs_fits b hf'.2.1⟩
      | .inr h => rb_handlers_fits cs hf'.2.2 p h
theorem rb_catchAll_fits : ∀ (ca : Option (List BInstr)), Fits.catchAll ca →
    ∀ c, ca = some c → ∀ i ∈ c, InstrRB i
  | none, _ => by simp
  | some b, hf => fun c hc => by
      have hf' : Fits.instrs b := hf
      cases hc
      exact rb_instrs_fits b hf'
end

/-! ## Expressions -/

/-- An expression of the fragment: the writer's `expr` bytes are read back by `expr`. -/
theorem rb_expr (e : List BInstr) (hf : Fits.instrs e) :
    ∃ bs, Emits (Binary.expr e) bs ∧ ReadsN expr bs e := by
  obtain ⟨b, eb, rb⟩ := rb_seq e (rb_instrs_fits e hf) 0x0B rfl (by decide)
  refine ⟨b ++ [0x0B], by simpa [Binary.expr] using emits_seq eb (emits_byte 0x0B), ?_⟩
  intro c rest hh hp hc
  have hlen : (b ++ [0x0B]).length ≤ c.bytes.size - c.pos := by
    have := congrArg List.length hc
    simp [Cursor.rest] at this; simp; omega
  have hk : 3 * (b.length + 1) < 4 * (c.bytes.size - c.pos) + 4 - 1 := by simp at hlen; omega
  obtain ⟨k, hk'⟩ : ∃ k, 4 * (c.bytes.size - c.pos) + 4 = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
  have hb := readsN_body "end" (rb k (by omega)) c rest hh hp hc
  simpa [expr, fuel, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    pure, StateT.pure, Except.bind, Except.pure, hk'] using hb

/-- An expression of the fragment decodes from its writer bytes with `exprOf` (no hint
table). -/
theorem exprOf_expr (e : List BInstr) (hf : Fits.instrs e) {o : Out}
    (h : (Binary.expr e).run {} = .ok ((), o)) : exprOf ⟨o.bytes⟩ = .ok e := by
  obtain ⟨bs, eb, rb⟩ := rb_expr e hf
  have ho := eb {}
  rw [h] at ho
  cases ho
  have := rb { bytes := ⟨bs.toArray⟩ } [] rfl (by simp) (by simp [Cursor.rest])
  simp only [StateT.run] at this
  simp [exprOf, run, checkHints, StateT.run, bind, StateT.bind, Except.bind, pure, StateT.pure,
    Except.pure, this, get, getThe, MonadStateOf.get, StateT.get, forIn, ForIn.forIn]
  simp [ByteArray.size]


end Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode
