module

public import Silmaril.Proofs.Wasm.Binary.Core.Readback.Types
public import Silmaril.Wasm.Binary.Core.OpcodesProps

public section

/-! # Read-back of instructions and expressions -/

namespace Silmaril.Proofs.Wasm.Binary.Core.Readback

open Silmaril.Wasm.Binary Silmaril.Wasm.Binary.Core Silmaril.Wasm.Binary.Core.Decode

/-! ## Immediates -/

theorem catch_complete : Complete Catch readCatch := by
  intro bs a h
  cases h with
  | catch_ hx hl =>
    unfold readCatch
    simp only [List.append_assoc]
    exact rb_bind (readByte_readsBack 0x00)
      (rb_bind (readIdx_complete hx) (rb_bind_nil (readIdx_complete hl) (rb_pure _)))
  | catchRef hx hl =>
    unfold readCatch
    simp only [List.append_assoc]
    exact rb_bind (readByte_readsBack 0x01)
      (rb_bind (readIdx_complete hx) (rb_bind_nil (readIdx_complete hl) (rb_pure _)))
  | catchAll hl =>
    unfold readCatch
    exact rb_bind (readByte_readsBack 0x02) (rb_bind_nil (readIdx_complete hl) (rb_pure _))
  | catchAllRef hl =>
    unfold readCatch
    exact rb_bind (readByte_readsBack 0x03) (rb_bind_nil (readIdx_complete hl) (rb_pure _))

theorem catch_ne_nil {b : Bytes} {c : Silmaril.Wasm.Catch} (h : Catch b c) : b ≠ [] := by
  cases h <;> simp

theorem offset_u64 {F : Forms} {b : Bytes} {m : Fin (2 ^ 64)} (h : Offset F b m) : U64 b m.val := by
  cases h with
  | u64 _ h => exact h
  | u32 h => exact UN.mono (by decide) h

theorem memArg_complete {F : Forms} : Complete (Memarg F) readMemArg := by
  intro bs a h
  cases h with
  | @mem0 bn bm a m hn ha hm =>
    unfold readMemArg
    refine rb_bind (readU_complete (by decide) hn) ?_
    rw [dite_eq_left ha]
    refine rb_bind_nil (readU_complete (by decide) (offset_u64 hm)) ?_
    rw [dite_eq_left m.isLt]
    exact rb_pure _
  | @memIdx bn bx bm n a x m _ hn lo hi ha hx hm =>
    obtain ⟨av, hav⟩ := a
    simp only at ha
    subst ha
    unfold readMemArg
    simp only [List.append_assoc]
    refine rb_bind (readU_complete (by decide) hn) ?_
    rw [dite_eq_right (by omega), dite_eq_left hi]
    refine rb_bind (readIdx_complete hx) (rb_bind_nil (readU_complete (by decide) (offset_u64 hm)) ?_)
    rw [dite_eq_left m.isLt]
    exact rb_pure _

theorem reservedIdx_complete {k : Silmaril.Wasm.IndexKind} {allow : Bool} :
    Complete (ReservedIdx (k := k) allow) readIdx := by
  intro bs x h
  cases h with
  | idx _ h => exact readIdx_complete h
  | zero => exact readIdx_complete (show UN 32 [0x00] 0 from UN.byte 0 (by decide) (by decide))

theorem castOp_complete : Complete CastOp readCastOp := by
  intro bs a h
  cases h <;>
  · unfold readCastOp
    exact rb_bind_nil (readByte_readsBack _) (rb_pure _)

theorem toUInt8_toNat (op : UInt8) : op.toNat.toUInt8 = op :=
  UInt8.toNat_inj.mp (by simp)

theorem toByteArray_data {b : Bytes} : b.toByteArray.data.toList = b := by simp

/-! ## Opcode dispatch -/

/-- The opcodes of structured instructions, read by `readInstr` itself. -/
def structOps : List Nat := [0x02, 0x03, 0x04, 0x1F]

/-- The opcodes with a dedicated arm in `readInstr` or `readPlain`. -/
def plainOps : List Nat := [0x02, 0x03, 0x04, 0x1F, 0x08, 0x0C, 0x0D, 0x0E, 0x10, 0x11, 0x12,
  0x13, 0x14, 0x15, 0x1C, 0x20, 0x21, 0x22, 0x23, 0x24, 0x25, 0x26, 0xD0, 0xD2, 0xD5, 0xD6, 0x41,
  0x42, 0x43, 0x44, 0x3F, 0x40, 0xFC, 0xFB, 0xFD]

theorem readInstr_plain (fuel n : Nat) (h : n ∉ structOps) :
    readInstr (fuel + 1) n = readPlain n := by
  rw [readInstr] <;> (intro e; subst e; simp [structOps] at h)

theorem readPlain_opOnly (n : Nat) (h : n ∉ plainOps) : readPlain n = readOpOnly n := by
  rw [readPlain] <;> (intro e; subst e; simp [plainOps] at h)

theorem plainOp_not {op : UInt8} {i : Silmaril.Wasm.Instr} (h : PlainOp op i) :
    op.toNat ∉ plainOps := by
  cases h <;> decide

theorem memOp_not {op : UInt8} {mk : Silmaril.Wasm.MemIdx → Silmaril.Wasm.MemArg → Silmaril.Wasm.Instr}
    (h : MemOp op mk) : op.toNat ∉ plainOps := by
  cases h <;> decide

theorem plainOp_readsBack {op : UInt8} {i : Silmaril.Wasm.Instr} (h : PlainOp op i) :
    ReadsBack (readPlain op.toNat) [] i := by
  rw [readPlain_opOnly _ (plainOp_not h)]
  unfold readOpOnly
  rw [toUInt8_toNat, h.lookup]
  exact rb_pure _

theorem memOp_readsBack {F : Forms} {op : UInt8}
    {mk : Silmaril.Wasm.MemIdx → Silmaril.Wasm.MemArg → Silmaril.Wasm.Instr} {b : Bytes}
    {x : Silmaril.Wasm.MemIdx} {ao : Silmaril.Wasm.MemArg} (h : MemOp op mk) (hm : Memarg F b (x, ao)) :
    ReadsBack (readPlain op.toNat) b (mk x ao) := by
  rw [readPlain_opOnly _ (memOp_not h)]
  unfold readOpOnly
  rw [toUInt8_toNat, h.plainOp?_eq_none, h.lookup]
  exact rb_bind_nil (memArg_complete hm) (rb_pure _)

theorem prefixFB_readsBack {b : Bytes} {n : Nat} {i : Silmaril.Wasm.Instr} (h : PrefixFBOp n i)
    (hn : U32 b n) : ReadsBack readGCInstr b i := by
  cases h <;>
  · unfold readGCInstr
    exact rb_bind_nil (readU_complete (by decide) hn) (rb_pure _)

theorem prefixFC_readsBack {b : Bytes} {n : Nat} {i : Silmaril.Wasm.Instr} (h : PrefixFCOp n i)
    (hn : U32 b n) : ReadsBack (readPlain 0xFC) b i := by
  cases h <;>
  · unfold readPlain
    exact rb_bind_nil (readU_complete (by decide) hn) (rb_pure _)

theorem prefixFD_readsBack {b : Bytes} {n : Nat} {i : Silmaril.Wasm.Instr} (h : PrefixFDOp n i)
    (hn : U32 b n) : ReadsBack readVecInstr b i := by
  have hlt : n < 512 := by cases h <;> decide
  unfold readVecInstr
  refine rb_bind_nil (readU_complete (by decide) hn) ?_
  rw [ite_eq_left hlt, h.lookup]
  exact rb_pure _

theorem fd_none {n : Nat} (h : prefixFDOp? n = none) :
    (if n < 512 then prefixFDOp? n else none) = none := by
  split <;> simp [h]

theorem vecMem_readsBack {F : Forms} {bn b : Bytes} {n : Nat}
    {mk : Silmaril.Wasm.MemIdx → Silmaril.Wasm.MemArg → Silmaril.Wasm.Instr}
    {x : Silmaril.Wasm.MemIdx} {ao : Silmaril.Wasm.MemArg} (h : VecMemOp n mk) (hn : U32 bn n)
    (hm : Memarg F b (x, ao)) : ReadsBack readVecInstr (bn ++ b) (mk x ao) := by
  unfold readVecInstr
  refine rb_bind (readU_complete (by decide) hn) ?_
  rw [fd_none h.prefixFDOp?_eq_none, h.lookup]
  exact rb_bind_nil (memArg_complete hm) (rb_pure _)

theorem vecMemLane_readsBack {F : Forms} {bn b : Bytes} {n : Nat}
    {mk : Silmaril.Wasm.MemIdx → Silmaril.Wasm.MemArg → Silmaril.Wasm.LaneIdx → Silmaril.Wasm.Instr}
    {x : Silmaril.Wasm.MemIdx} {ao : Silmaril.Wasm.MemArg} {l : UInt8} (h : VecMemLaneOp n mk)
    (hn : U32 bn n) (hm : Memarg F b (x, ao)) :
    ReadsBack readVecInstr (bn ++ (b ++ [l])) (mk x ao (laneOf l)) := by
  unfold readVecInstr
  refine rb_bind (readU_complete (by decide) hn) ?_
  obtain ⟨h₁, h₂⟩ := h.lookups_eq_none
  rw [fd_none h₁, h₂, h.lookup]
  exact rb_bind (memArg_complete hm) (rb_bind_nil (readByte_readsBack l) (rb_pure _))

theorem vecLane_readsBack {bn : Bytes} {n : Nat}
    {mk : Silmaril.Wasm.LaneIdx → Silmaril.Wasm.Instr} {l : UInt8} (h : VecLaneOp n mk)
    (hn : U32 bn n) : ReadsBack readVecInstr (bn ++ [l]) (mk (laneOf l)) := by
  unfold readVecInstr
  refine rb_bind (readU_complete (by decide) hn) ?_
  obtain ⟨h₁, h₂, h₃⟩ := h.lookups_eq_none
  rw [fd_none h₁, h₂, h₃, h.lookup]
  exact rb_bind_nil (readByte_readsBack l) (rb_pure _)

theorem vecBytes_readsBack {bs : Bytes} {n : Nat} (hl : bs.length = n) :
    ReadsBack (readBytes n) bs bs.toByteArray := by
  subst hl
  exact readBytes_readsBack bs

/-! ## Instructions other than the structured ones -/

/-- The shape of an instruction's encoding: an opcode that is not a terminator, and, when the
opcode is not a structured one, the rest is read back by `readPlain`. -/
def PlainShape (b : Bytes) (i : Silmaril.Wasm.Instr) : Prop :=
  ∃ op rest, b = op :: rest ∧ op ≠ 0x0B ∧ op ≠ 0x05 ∧
    (op.toNat ∉ structOps → ReadsBack (readPlain op.toNat) rest i)

theorem PlainShape.mk {op : UInt8} {rest : Bytes} {i : Silmaril.Wasm.Instr}
    (h₀ : op ≠ 0x0B ∧ op ≠ 0x05) (h : op.toNat ∉ structOps → ReadsBack (readPlain op.toNat) rest i) :
    PlainShape ([op] ++ rest) i :=
  ⟨op, rest, rfl, h₀.1, h₀.2, h⟩

theorem PlainShape.structured {op : UInt8} {rest : Bytes} {i : Silmaril.Wasm.Instr}
    (h₀ : op ≠ 0x0B ∧ op ≠ 0x05) (hs : op.toNat ∈ structOps) : PlainShape ([op] ++ rest) i :=
  ⟨op, rest, rfl, h₀.1, h₀.2, fun h => (h hs).elim⟩

theorem plainShape {F : Forms} {b : Bytes} {i : Silmaril.Wasm.Instr} (h : Instr F b i) :
    PlainShape b i := by
  cases h with
  | plain h => exact PlainShape.mk (rest := []) h.ne_end (fun _ => plainOp_readsBack h)
  | prefixFB h hn => exact PlainShape.mk (by decide) (fun _ => prefixFB_readsBack h hn)
  | prefixFC h hn => exact PlainShape.mk (by decide) (fun _ => prefixFC_readsBack h hn)
  | prefixFD h hn => exact PlainShape.mk (by decide) (fun _ => prefixFD_readsBack h hn)
  | selectT h =>
    exact PlainShape.mk (by decide) (fun _ =>
      rb_bind_nil (readVec_complete valType_complete valType_ne_nil h) (rb_pure _))
  | block => simp only [List.append_assoc]; exact PlainShape.structured (by decide) (by decide)
  | loop => simp only [List.append_assoc]; exact PlainShape.structured (by decide) (by decide)
  | if_ => simp only [List.append_assoc]; exact PlainShape.structured (by decide) (by decide)
  | ifElse => simp only [List.append_assoc]; exact PlainShape.structured (by decide) (by decide)
  | tryTable => simp only [List.append_assoc]; exact PlainShape.structured (by decide) (by decide)
  | throw h => exact PlainShape.mk (by decide) (fun _ => rb_bind_nil (readIdx_complete h) (rb_pure _))
  | br h => exact PlainShape.mk (by decide) (fun _ => rb_bind_nil (readIdx_complete h) (rb_pure _))
  | brIf h => exact PlainShape.mk (by decide) (fun _ => rb_bind_nil (readIdx_complete h) (rb_pure _))
  | brTable h h' =>
    simp only [List.append_assoc]
    exact PlainShape.mk (by decide) (fun _ =>
      rb_bind (readVec_complete readIdx_complete index_ne_nil h)
        (rb_bind_nil (readIdx_complete h') (rb_pure _)))
  | call h => exact PlainShape.mk (by decide) (fun _ => rb_bind_nil (readIdx_complete h) (rb_pure _))
  | callIndirect hy hx =>
    simp only [List.append_assoc]
    exact PlainShape.mk (by decide) (fun _ =>
      rb_bind (readIdx_complete hy) (rb_bind_nil (reservedIdx_complete hx) (rb_pure _)))
  | returnCall h =>
    exact PlainShape.mk (by decide) (fun _ => rb_bind_nil (readIdx_complete h) (rb_pure _))
  | returnCallIndirect hy hx =>
    simp only [List.append_assoc]
    exact PlainShape.mk (by decide) (fun _ =>
      rb_bind (readIdx_complete hy) (rb_bind_nil (readIdx_complete hx) (rb_pure _)))
  | callRef h =>
    exact PlainShape.mk (by decide) (fun _ => rb_bind_nil (readIdx_complete h) (rb_pure _))
  | returnCallRef h =>
    exact PlainShape.mk (by decide) (fun _ => rb_bind_nil (readIdx_complete h) (rb_pure _))
  | brOnNull h =>
    exact PlainShape.mk (by decide) (fun _ => rb_bind_nil (readIdx_complete h) (rb_pure _))
  | brOnNonNull h =>
    exact PlainShape.mk (by decide) (fun _ => rb_bind_nil (readIdx_complete h) (rb_pure _))
  | brOnCast hn hc hl ht₁ ht₂ =>
    simp only [List.append_assoc]
    exact PlainShape.mk (by decide) (fun _ =>
      rb_bind (readU_complete (by decide) hn) (rb_bind (castOp_complete hc)
        (rb_bind (readIdx_complete hl) (rb_bind (heapType_complete ht₁)
          (rb_bind_nil (heapType_complete ht₂) (rb_pure _))))))
  | brOnCastFail hn hc hl ht₁ ht₂ =>
    simp only [List.append_assoc]
    exact PlainShape.mk (by decide) (fun _ =>
      rb_bind (readU_complete (by decide) hn) (rb_bind (castOp_complete hc)
        (rb_bind (readIdx_complete hl) (rb_bind (heapType_complete ht₁)
          (rb_bind_nil (heapType_complete ht₂) (rb_pure _))))))
  | localGet h =>
    exact PlainShape.mk (by decide) (fun _ => rb_bind_nil (readIdx_complete h) (rb_pure _))
  | localSet h =>
    exact PlainShape.mk (by decide) (fun _ => rb_bind_nil (readIdx_complete h) (rb_pure _))
  | localTee h =>
    exact PlainShape.mk (by decide) (fun _ => rb_bind_nil (readIdx_complete h) (rb_pure _))
  | globalGet h =>
    exact PlainShape.mk (by decide) (fun _ => rb_bind_nil (readIdx_complete h) (rb_pure _))
  | globalSet h =>
    exact PlainShape.mk (by decide) (fun _ => rb_bind_nil (readIdx_complete h) (rb_pure _))
  | tableGet h =>
    exact PlainShape.mk (by decide) (fun _ => rb_bind_nil (readIdx_complete h) (rb_pure _))
  | tableSet h =>
    exact PlainShape.mk (by decide) (fun _ => rb_bind_nil (readIdx_complete h) (rb_pure _))
  | tableInit hn hy hx =>
    simp only [List.append_assoc]
    exact PlainShape.mk (by decide) (fun _ =>
      rb_bind (readU_complete (by decide) hn) (rb_bind (readIdx_complete hy)
        (rb_bind_nil (readIdx_complete hx) (rb_pure _))))
  | elemDrop hn h =>
    simp only [List.append_assoc]
    exact PlainShape.mk (by decide) (fun _ =>
      rb_bind (readU_complete (by decide) hn) (rb_bind_nil (readIdx_complete h) (rb_pure _)))
  | tableCopy hn h₁ h₂ =>
    simp only [List.append_assoc]
    exact PlainShape.mk (by decide) (fun _ =>
      rb_bind (readU_complete (by decide) hn) (rb_bind (readIdx_complete h₁)
        (rb_bind_nil (readIdx_complete h₂) (rb_pure _))))
  | tableGrow hn h =>
    simp only [List.append_assoc]
    exact PlainShape.mk (by decide) (fun _ =>
      rb_bind (readU_complete (by decide) hn) (rb_bind_nil (readIdx_complete h) (rb_pure _)))
  | tableSize hn h =>
    simp only [List.append_assoc]
    exact PlainShape.mk (by decide) (fun _ =>
      rb_bind (readU_complete (by decide) hn) (rb_bind_nil (readIdx_complete h) (rb_pure _)))
  | tableFill hn h =>
    simp only [List.append_assoc]
    exact PlainShape.mk (by decide) (fun _ =>
      rb_bind (readU_complete (by decide) hn) (rb_bind_nil (readIdx_complete h) (rb_pure _)))
  | mem h hm => exact PlainShape.mk h.ne_end (fun _ => memOp_readsBack h hm)
  | memorySize h =>
    exact PlainShape.mk (by decide) (fun _ => rb_bind_nil (reservedIdx_complete h) (rb_pure _))
  | memoryGrow h =>
    exact PlainShape.mk (by decide) (fun _ => rb_bind_nil (reservedIdx_complete h) (rb_pure _))
  | memoryInit hn hy hx =>
    simp only [List.append_assoc]
    exact PlainShape.mk (by decide) (fun _ =>
      rb_bind (readU_complete (by decide) hn) (rb_bind (readIdx_complete hy)
        (rb_bind_nil (reservedIdx_complete hx) (rb_pure _))))
  | dataDrop hn h =>
    simp only [List.append_assoc]
    exact PlainShape.mk (by decide) (fun _ =>
      rb_bind (readU_complete (by decide) hn) (rb_bind_nil (readIdx_complete h) (rb_pure _)))
  | memoryCopy hn h₁ h₂ =>
    simp only [List.append_assoc]
    exact PlainShape.mk (by decide) (fun _ =>
      rb_bind (readU_complete (by decide) hn) (rb_bind (reservedIdx_complete h₁)
        (rb_bind_nil (reservedIdx_complete h₂) (rb_pure _))))
  | memoryFill hn h =>
    simp only [List.append_assoc]
    exact PlainShape.mk (by decide) (fun _ =>
      rb_bind (readU_complete (by decide) hn) (rb_bind_nil (reservedIdx_complete h) (rb_pure _)))
  | refNull h =>
    exact PlainShape.mk (by decide) (fun _ => rb_bind_nil (heapType_complete h) (rb_pure _))
  | refFunc h =>
    exact PlainShape.mk (by decide) (fun _ => rb_bind_nil (readIdx_complete h) (rb_pure _))
  | refTest hn h =>
    simp only [List.append_assoc]
    exact PlainShape.mk (by decide) (fun _ =>
      rb_bind (readU_complete (by decide) hn) (rb_bind_nil (heapType_complete h) (rb_pure _)))
  | refTestNull hn h =>
    simp only [List.append_assoc]
    exact PlainShape.mk (by decide) (fun _ =>
      rb_bind (readU_complete (by decide) hn) (rb_bind_nil (heapType_complete h) (rb_pure _)))
  | refCast hn h =>
    simp only [List.append_assoc]
    exact PlainShape.mk (by decide) (fun _ =>
      rb_bind (readU_complete (by decide) hn) (rb_bind_nil (heapType_complete h) (rb_pure _)))
  | refCastNull hn h =>
    simp only [List.append_assoc]
    exact PlainShape.mk (by decide) (fun _ =>
      rb_bind (readU_complete (by decide) hn) (rb_bind_nil (heapType_complete h) (rb_pure _)))
  | structNew hn h =>
    simp only [List.append_assoc]
    exact PlainShape.mk (by decide) (fun _ =>
      rb_bind (readU_complete (by decide) hn) (rb_bind_nil (readIdx_complete h) (rb_pure _)))
  | structNewDefault hn h =>
    simp only [List.append_assoc]
    exact PlainShape.mk (by decide) (fun _ =>
      rb_bind (readU_complete (by decide) hn) (rb_bind_nil (readIdx_complete h) (rb_pure _)))
  | arrayNew hn h =>
    simp only [List.append_assoc]
    exact PlainShape.mk (by decide) (fun _ =>
      rb_bind (readU_complete (by decide) hn) (rb_bind_nil (readIdx_complete h) (rb_pure _)))
  | arrayNewDefault hn h =>
    simp only [List.append_assoc]
    exact PlainShape.mk (by decide) (fun _ =>
      rb_bind (readU_complete (by decide) hn) (rb_bind_nil (readIdx_complete h) (rb_pure _)))
  | arrayGet hn h =>
    simp only [List.append_assoc]
    exact PlainShape.mk (by decide) (fun _ =>
      rb_bind (readU_complete (by decide) hn) (rb_bind_nil (readIdx_complete h) (rb_pure _)))
  | arrayGetS hn h =>
    simp only [List.append_assoc]
    exact PlainShape.mk (by decide) (fun _ =>
      rb_bind (readU_complete (by decide) hn) (rb_bind_nil (readIdx_complete h) (rb_pure _)))
  | arrayGetU hn h =>
    simp only [List.append_assoc]
    exact PlainShape.mk (by decide) (fun _ =>
      rb_bind (readU_complete (by decide) hn) (rb_bind_nil (readIdx_complete h) (rb_pure _)))
  | arraySet hn h =>
    simp only [List.append_assoc]
    exact PlainShape.mk (by decide) (fun _ =>
      rb_bind (readU_complete (by decide) hn) (rb_bind_nil (readIdx_complete h) (rb_pure _)))
  | arrayFill hn h =>
    simp only [List.append_assoc]
    exact PlainShape.mk (by decide) (fun _ =>
      rb_bind (readU_complete (by decide) hn) (rb_bind_nil (readIdx_complete h) (rb_pure _)))
  | structGet hn h h' =>
    simp only [List.append_assoc]
    exact PlainShape.mk (by decide) (fun _ =>
      rb_bind (readU_complete (by decide) hn) (rb_bind (readIdx_complete h)
        (rb_bind_nil (readIdx_complete h') (rb_pure _))))
  | structGetS hn h h' =>
    simp only [List.append_assoc]
    exact PlainShape.mk (by decide) (fun _ =>
      rb_bind (readU_complete (by decide) hn) (rb_bind (readIdx_complete h)
        (rb_bind_nil (readIdx_complete h') (rb_pure _))))
  | structGetU hn h h' =>
    simp only [List.append_assoc]
    exact PlainShape.mk (by decide) (fun _ =>
      rb_bind (readU_complete (by decide) hn) (rb_bind (readIdx_complete h)
        (rb_bind_nil (readIdx_complete h') (rb_pure _))))
  | structSet hn h h' =>
    simp only [List.append_assoc]
    exact PlainShape.mk (by decide) (fun _ =>
      rb_bind (readU_complete (by decide) hn) (rb_bind (readIdx_complete h)
        (rb_bind_nil (readIdx_complete h') (rb_pure _))))
  | arrayNewData hn h h' =>
    simp only [List.append_assoc]
    exact PlainShape.mk (by decide) (fun _ =>
      rb_bind (readU_complete (by decide) hn) (rb_bind (readIdx_complete h)
        (rb_bind_nil (readIdx_complete h') (rb_pure _))))
  | arrayNewElem hn h h' =>
    simp only [List.append_assoc]
    exact PlainShape.mk (by decide) (fun _ =>
      rb_bind (readU_complete (by decide) hn) (rb_bind (readIdx_complete h)
        (rb_bind_nil (readIdx_complete h') (rb_pure _))))
  | arrayCopy hn h h' =>
    simp only [List.append_assoc]
    exact PlainShape.mk (by decide) (fun _ =>
      rb_bind (readU_complete (by decide) hn) (rb_bind (readIdx_complete h)
        (rb_bind_nil (readIdx_complete h') (rb_pure _))))
  | arrayInitData hn h h' =>
    simp only [List.append_assoc]
    exact PlainShape.mk (by decide) (fun _ =>
      rb_bind (readU_complete (by decide) hn) (rb_bind (readIdx_complete h)
        (rb_bind_nil (readIdx_complete h') (rb_pure _))))
  | arrayInitElem hn h h' =>
    simp only [List.append_assoc]
    exact PlainShape.mk (by decide) (fun _ =>
      rb_bind (readU_complete (by decide) hn) (rb_bind (readIdx_complete h)
        (rb_bind_nil (readIdx_complete h') (rb_pure _))))
  | arrayNewFixed hn h h' =>
    simp only [List.append_assoc]
    exact PlainShape.mk (by decide) (fun _ =>
      rb_bind (readU_complete (by decide) hn) (rb_bind (readIdx_complete h)
        (rb_bind_nil (readIdx_complete (k := .type_) (a := ⟨_⟩) h') (rb_pure _))))
  | i32Const h =>
    cases h with
    | mk h => exact PlainShape.mk (by decide) (fun _ =>
        rb_bind_nil (readS_complete (by decide) h) (rb_pure _))
  | i64Const h =>
    cases h with
    | mk h => exact PlainShape.mk (by decide) (fun _ =>
        rb_bind_nil (readS_complete (by decide) h) (rb_pure _))
  | f32Const h =>
    cases h with
    | mk hl =>
      rename_i b
      refine PlainShape.mk (by decide) (fun _ => ?_)
      refine rb_bind_nil (vecBytes_readsBack (n := 4) hl) ?_
      rw [toByteArray_data]
      exact rb_pure _
  | f64Const h =>
    cases h with
    | mk hl =>
      rename_i b
      refine PlainShape.mk (by decide) (fun _ => ?_)
      refine rb_bind_nil (vecBytes_readsBack (n := 8) hl) ?_
      rw [toByteArray_data]
      exact rb_pure _
  | vecMem h hn hm =>
    simp only [List.append_assoc]
    exact PlainShape.mk (by decide) (fun _ => vecMem_readsBack h hn hm)
  | vecMemLane h hn hm =>
    simp only [List.append_assoc]
    exact PlainShape.mk (by decide) (fun _ => vecMemLane_readsBack h hn hm)
  | vecConst hn hl =>
    simp only [List.append_assoc]
    refine PlainShape.mk (by decide) (fun _ => ?_)
    refine rb_bind (readU_complete (by decide) hn) (rb_bind_nil (vecBytes_readsBack hl) ?_)
    rw [toByteArray_data]
    exact rb_pure _
  | vecShuffle hn hl =>
    simp only [List.append_assoc]
    refine PlainShape.mk (by decide) (fun _ => ?_)
    refine rb_bind (readU_complete (by decide) hn) (rb_bind_nil (vecBytes_readsBack hl) ?_)
    rw [toByteArray_data]
    exact rb_pure _
  | vecLane h hn =>
    simp only [List.append_assoc]
    exact PlainShape.mk (by decide) (fun _ => vecLane_readsBack h hn)

/-! ## Structured instructions, sequences and expressions -/

/-- The sequence part of the induction at a fuel. -/
def SeqReads (F : Forms) (fuel : Nat) : Prop :=
  ∀ {b : Bytes} {is : List Silmaril.Wasm.Instr}, Instrs F b is → ∀ {t : UInt8}, (t = 0x0B ∨ t = 0x05) →
    b.length + 1 ≤ fuel → ReadsBack (readSeq fuel) (b ++ [t]) (is, t)

theorem structOps_sub {n : Nat} (h : n ∈ structOps) : n ∈ plainOps := by
  simp only [structOps, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide

theorem structured_readsBack {F : Forms} {f : Nat} (ih : SeqReads F f) {b : Bytes}
    {i : Silmaril.Wasm.Instr} (h : Instr F b i) {op : UInt8} {rest : Bytes} (hb : b = op :: rest)
    (hs : op.toNat ∈ structOps) (hl : b.length ≤ f + 1) :
    ReadsBack (readInstr (f + 1) op.toNat) rest i := by
  cases h
  case block bt body t is ht hbody =>
    simp only [List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    simp only [List.length_append, List.length_singleton] at hl
    show ReadsBack (readInstr (f + 1) 2) _ _
    rw [readInstr]
    refine rb_bind (blockType_complete ht) ?_
    exact rb_bind_nil (ih hbody (Or.inl rfl) (by omega)) (rb_pure _)
  case loop bt body t is ht hbody =>
    simp only [List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    simp only [List.length_append, List.length_singleton] at hl
    show ReadsBack (readInstr (f + 1) 3) _ _
    rw [readInstr]
    refine rb_bind (blockType_complete ht) ?_
    exact rb_bind_nil (ih hbody (Or.inl rfl) (by omega)) (rb_pure _)
  case if_ bt body t is ht hbody =>
    simp only [List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    simp only [List.length_append, List.length_singleton] at hl
    show ReadsBack (readInstr (f + 1) 4) _ _
    rw [readInstr]
    refine rb_bind (blockType_complete ht) ?_
    exact rb_bind_nil (ih hbody (Or.inl rfl) (by omega)) (rb_pure _)
  case ifElse bt b₁ b₂ t is₁ is₂ ht h₁ h₂ =>
    simp only [List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    simp only [List.length_append, List.length_singleton] at hl
    show ReadsBack (readInstr (f + 1) 4) _ _
    rw [readInstr]
    refine rb_bind (blockType_complete ht) ?_
    rw [show b₁ ++ 0x05 :: (b₂ ++ [0x0B]) = (b₁ ++ [0x05]) ++ (b₂ ++ [0x0B]) by simp]
    exact rb_bind (ih h₁ (Or.inr rfl) (by omega))
      (rb_bind_nil (ih h₂ (Or.inl rfl) (by omega)) (rb_pure _))
  case tryTable bt bc body t cs is ht hc hbody =>
    simp only [List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    simp only [List.length_append, List.length_singleton] at hl
    show ReadsBack (readInstr (f + 1) 0x1F) _ _
    rw [readInstr]
    refine rb_bind (blockType_complete ht) ?_
    refine rb_bind (readVec_complete catch_complete catch_ne_nil hc) ?_
    exact rb_bind_nil (ih hbody (Or.inl rfl) (by omega)) (rb_pure _)
  all_goals
    simp only [List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    first
    | exact absurd hs (by decide)
    | exact absurd (structOps_sub hs) (plainOp_not ‹_›)
    | exact absurd (structOps_sub hs) (memOp_not ‹_›)

theorem instr_seq_readsBack {F : Forms} (fuel : Nat) :
    (∀ {b : Bytes} {i : Silmaril.Wasm.Instr}, Instr F b i → b.length ≤ fuel →
      ∃ op rest, b = op :: rest ∧ op ≠ 0x0B ∧ op ≠ 0x05 ∧
        ReadsBack (readInstr fuel op.toNat) rest i) ∧ SeqReads F fuel := by
  induction fuel with
  | zero =>
    refine ⟨fun h hl => ?_, fun _ _ hl => by omega⟩
    obtain ⟨op, rest, rfl, -⟩ := plainShape h
    simp at hl
  | succ f ih =>
    have instr : ∀ {b : Bytes} {i : Silmaril.Wasm.Instr}, Instr F b i → b.length ≤ f + 1 →
        ∃ op rest, b = op :: rest ∧ op ≠ 0x0B ∧ op ≠ 0x05 ∧
          ReadsBack (readInstr (f + 1) op.toNat) rest i := by
      intro b i h hl
      obtain ⟨op, rest, hb, h₁, h₂, hp⟩ := plainShape h
      refine ⟨op, rest, hb, h₁, h₂, ?_⟩
      by_cases hs : op.toNat ∈ structOps
      · exact structured_readsBack ih.2 h hb hs hl
      · rw [readInstr_plain f _ hs]
        exact hp hs
    refine ⟨instr, ?_⟩
    intro b is h t ht hl
    cases h with
    | nil =>
      rw [readSeq]
      rcases ht with rfl | rfl <;> exact rb_bind_nil (readByte_readsBack _) (rb_pure _)
    | cons hi hs =>
      rename_i bi bs _ _
      simp only [List.length_append] at hl
      obtain ⟨op, rest, rfl, h₁, h₂, hr⟩ := ih.1 hi (by omega)
      simp only [List.length_cons] at hl
      rw [readSeq]
      simp only [List.cons_append, List.append_assoc]
      refine rb_bind (bs := [op]) (readByte_readsBack op) ?_
      have hne : (op == 0x0B || op == 0x05) = false := by simp [h₁, h₂]
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact rb_bind hr (rb_bind_nil (ih.2 hs ht (by omega)) (rb_pure _))

theorem readSeq_complete {F : Forms} {b : Bytes} {is : List Silmaril.Wasm.Instr} (h : Instrs F b is)
    {t : UInt8} (ht : t = 0x0B ∨ t = 0x05) (fuel : Nat) (hf : b.length + 1 ≤ fuel) :
    ReadsBack (readSeq fuel) (b ++ [t]) (is, t) :=
  (instr_seq_readsBack fuel).2 h ht hf

theorem readExpr_complete {F : Forms} : Complete (Expr F) readExpr := by
  intro bs e h
  cases h with
  | mk h =>
    rename_i b
    intro c rest hp hc
    unfold readExpr
    have hr := remaining_eq hc
    simp only [List.length_append, List.length_singleton] at hr
    simp only [remaining, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_pure]
    rw [readSeq_complete h (Or.inl rfl) (c.bytes.size - c.pos + 1) (by omega) hp hc, ok_bind]
    rfl

end Silmaril.Proofs.Wasm.Binary.Core.Readback
