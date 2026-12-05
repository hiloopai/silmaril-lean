module

public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Instr
public import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Module
public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Ops.Thms

public section

/-! # Readback of SIMD and relaxed SIMD instructions

The writer emits `0xFD`, a `u32` sub-opcode and the immediates; the decoder reads the
sub-opcode `c` and runs `simdInstr`, an ordered chain of table lookups. For a code of
one family every lookup before that family's must miss. `simdChecks c` lists those
misses in the chain's order, and `MissAll` checks, by kernel evaluation of the finite
opcode tables, that a whole family's codes miss every earlier lookup. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode

open Silmaril.Wasm.Wax.Full.Binary.Decode
open Silmaril.Wasm.Wax.Full.Target
open Silmaril.Wasm.Wax.Full.Binary (Enc Out uleb sleb)
open Silmaril.Wasm.Wax.Full

/-! ## Disjointness of the opcode tables -/

/-- The lookups of `simdInstr` in order, each `true` when it misses `c`: vec loads,
load-splat, load-lane, store-lane, the codes `11`, `12`, `13`, `82`, splat, extract,
replace, test, bitmask, shift, unop, binop. -/
@[expose] def simdChecks (c : Nat) : List Bool :=
  [(ofCode VecLoadOp.all vecLoadCode? c).isNone,
   (LaneWidth.all.find? (loadSplatCode · == c)).isNone,
   (LaneWidth.all.find? (loadLaneCode · == c)).isNone,
   (LaneWidth.all.find? (storeLaneCode · == c)).isNone,
   c != 11, c != 12, c != 13, c != 82,
   (shapes.find? (Binary.vecSplatCode · == c)).isNone,
   (ofCode extractOps (fun p => Binary.vecExtractCode p.1 p.2) c).isNone,
   (shapes.find? (Binary.vecReplaceCode · == c)).isNone,
   (ofCode VecTestOp.all Binary.vecTestCode c).isNone,
   (ofCode shapes Binary.vecBitmaskCode c).isNone,
   (ofCode VecShiftOp.all Binary.vecShiftCode c).isNone,
   (ofCode VecUnOp.all Binary.vecUnOpCode c).isNone,
   (ofCode VecBinOp.all Binary.vecBinOpCode c).isNone]

/-- The first `k` lookups of `simdInstr` miss `c`. -/
@[expose] def SimdMiss (k c : Nat) : Prop := ((simdChecks c).take k).all id = true

instance (k c : Nat) : Decidable (SimdMiss k c) := inferInstanceAs (Decidable (_ = true))

theorem SimdMiss.get {k c : Nat} (h : SimdMiss k c) (i : Nat) (hi : i < k) (hl : i < 16) :
    (simdChecks c)[i]'(by simpa [simdChecks] using hl) = true := by
  have hm : (simdChecks c)[i]'(by simpa [simdChecks] using hl) ∈ (simdChecks c).take k := by
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp [simdChecks]; omega, by simp⟩
  have := List.all_eq_true.mp h _ hm
  simpa using this

theorem SimdMiss.m0 {k c : Nat} (h : SimdMiss k c) (hk : 0 < k) :
    ofCode VecLoadOp.all vecLoadCode? c = none :=
  Option.isNone_iff_eq_none.mp (h.get 0 hk (by decide))

theorem SimdMiss.m1 {k c : Nat} (h : SimdMiss k c) (hk : 1 < k) :
    LaneWidth.all.find? (loadSplatCode · == c) = none :=
  Option.isNone_iff_eq_none.mp (h.get 1 hk (by decide))

theorem SimdMiss.m2 {k c : Nat} (h : SimdMiss k c) (hk : 2 < k) :
    LaneWidth.all.find? (loadLaneCode · == c) = none :=
  Option.isNone_iff_eq_none.mp (h.get 2 hk (by decide))

theorem SimdMiss.m3 {k c : Nat} (h : SimdMiss k c) (hk : 3 < k) :
    LaneWidth.all.find? (storeLaneCode · == c) = none :=
  Option.isNone_iff_eq_none.mp (h.get 3 hk (by decide))

theorem SimdMiss.m4 {k c : Nat} (h : SimdMiss k c) (hk : 4 < k) :
    c ≠ 11 :=
  bne_iff_ne.mp (h.get 4 hk (by decide))

theorem SimdMiss.m5 {k c : Nat} (h : SimdMiss k c) (hk : 5 < k) :
    c ≠ 12 :=
  bne_iff_ne.mp (h.get 5 hk (by decide))

theorem SimdMiss.m6 {k c : Nat} (h : SimdMiss k c) (hk : 6 < k) :
    c ≠ 13 :=
  bne_iff_ne.mp (h.get 6 hk (by decide))

theorem SimdMiss.m7 {k c : Nat} (h : SimdMiss k c) (hk : 7 < k) :
    c ≠ 82 :=
  bne_iff_ne.mp (h.get 7 hk (by decide))

theorem SimdMiss.m8 {k c : Nat} (h : SimdMiss k c) (hk : 8 < k) :
    shapes.find? (Binary.vecSplatCode · == c) = none :=
  Option.isNone_iff_eq_none.mp (h.get 8 hk (by decide))

theorem SimdMiss.m9 {k c : Nat} (h : SimdMiss k c) (hk : 9 < k) :
    ofCode extractOps (fun p => Binary.vecExtractCode p.1 p.2) c = none :=
  Option.isNone_iff_eq_none.mp (h.get 9 hk (by decide))

theorem SimdMiss.m10 {k c : Nat} (h : SimdMiss k c) (hk : 10 < k) :
    shapes.find? (Binary.vecReplaceCode · == c) = none :=
  Option.isNone_iff_eq_none.mp (h.get 10 hk (by decide))

theorem SimdMiss.m11 {k c : Nat} (h : SimdMiss k c) (hk : 11 < k) :
    ofCode VecTestOp.all Binary.vecTestCode c = none :=
  Option.isNone_iff_eq_none.mp (h.get 11 hk (by decide))

theorem SimdMiss.m12 {k c : Nat} (h : SimdMiss k c) (hk : 12 < k) :
    ofCode shapes Binary.vecBitmaskCode c = none :=
  Option.isNone_iff_eq_none.mp (h.get 12 hk (by decide))

theorem SimdMiss.m13 {k c : Nat} (h : SimdMiss k c) (hk : 13 < k) :
    ofCode VecShiftOp.all Binary.vecShiftCode c = none :=
  Option.isNone_iff_eq_none.mp (h.get 13 hk (by decide))

theorem SimdMiss.m14 {k c : Nat} (h : SimdMiss k c) (hk : 14 < k) :
    ofCode VecUnOp.all Binary.vecUnOpCode c = none :=
  Option.isNone_iff_eq_none.mp (h.get 14 hk (by decide))

theorem SimdMiss.m15 {k c : Nat} (h : SimdMiss k c) (hk : 15 < k) :
    ofCode VecBinOp.all Binary.vecBinOpCode c = none :=
  Option.isNone_iff_eq_none.mp (h.get 15 hk (by decide))

/-- Skip the lookups of `simdInstr` that `h : SimdMiss k c` shows miss. -/
macro "simd_skip " h:term : tactic => `(tactic| (
  unfold simdInstr
  try simp only [SimdMiss.m0 $h (by decide), ↓reduceIte]
  try simp only [SimdMiss.m1 $h (by decide), ↓reduceIte]
  try simp only [SimdMiss.m2 $h (by decide), ↓reduceIte]
  try simp only [SimdMiss.m3 $h (by decide), ↓reduceIte]
  try simp only [SimdMiss.m4 $h (by decide), ↓reduceIte]
  try simp only [SimdMiss.m5 $h (by decide), ↓reduceIte]
  try simp only [SimdMiss.m6 $h (by decide), ↓reduceIte]
  try simp only [SimdMiss.m7 $h (by decide), ↓reduceIte]
  try simp only [SimdMiss.m8 $h (by decide), ↓reduceIte]
  try simp only [SimdMiss.m9 $h (by decide), ↓reduceIte]
  try simp only [SimdMiss.m10 $h (by decide), ↓reduceIte]
  try simp only [SimdMiss.m11 $h (by decide), ↓reduceIte]
  try simp only [SimdMiss.m12 $h (by decide), ↓reduceIte]
  try simp only [SimdMiss.m13 $h (by decide), ↓reduceIte]
  try simp only [SimdMiss.m14 $h (by decide), ↓reduceIte]
  try simp only [SimdMiss.m15 $h (by decide), ↓reduceIte]
))

/-- A family's codes are `u32`s and miss the first `k` lookups of `simdInstr`. -/
@[expose] def MissAll {α : Type} (all : List α) (code : α → Option Nat) (k : Nat) : Bool :=
  all.all fun x => (code x).all fun c => decide (c < 2 ^ 32) && ((simdChecks c).take k).all id

theorem MissAll.get {α : Type} {all : List α} {code : α → Option Nat} {k : Nat}
    (h : MissAll all code k = true) {x : α} (hx : x ∈ all) {c : Nat} (hc : code x = some c) :
    c < 2 ^ 32 ∧ SimdMiss k c := by
  have := List.all_eq_true.mp h x hx
  simp only [hc, Option.all_some, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this

theorem vecTest_miss : MissAll VecTestOp.all Binary.vecTestCode 11 = true := by decide +kernel
theorem vecBitmask_miss : MissAll shapes Binary.vecBitmaskCode 12 = true := by decide +kernel
theorem vecShift_miss : MissAll VecShiftOp.all Binary.vecShiftCode 13 = true := by decide +kernel
theorem vecUnOp_miss : MissAll VecUnOp.all Binary.vecUnOpCode 14 = true := by decide +kernel
theorem vecBinOp_miss : MissAll VecBinOp.all Binary.vecBinOpCode 15 = true := by decide +kernel
theorem vecTernOp_miss : MissAll VecTernOp.all Binary.vecTernOpCode 16 = true := by decide +kernel

theorem emits_simd {c : Nat} (hc : c < 2 ^ 32) : Emits (Binary.simd c) (0xFD :: uleb c) := by
  simpa [Binary.simd] using emits_seq (emits_byte 0xFD) (emits_u32 "SIMD opcode" hc)

/-- A `0xFD` instruction: the writer emits `0xFD`, the sub-opcode `c` and `imm`, and
`simdInstr` reads `imm` at `c`. -/
theorem rb_simd {i : BInstr} {c : Nat} (hc : c < 2 ^ 32) {imm : List UInt8}
    (he : Emits (Binary.instr i) (0xFD :: (uleb c ++ imm)))
    (hr : ∀ s, ReadsN (simdInstr s c) imm i) : InstrRB i :=
  rb_leaf 0xFD he (by decide) fun s => by
    simp only [UInt8.reduceToNat, plainInstr]
    exact readsN_bind (readsN_of_reads (reads_u32 _ hc)) (hr s)

/-! ## Immediates -/

theorem emits_laneIdx {lane bound : Nat} (h : lane < bound) :
    Emits (Binary.laneIdx lane bound) [lane.toUInt8] := by
  simpa [Binary.laneIdx, h] using emits_byte lane

theorem reads_lane {l : Nat} (h : l < 256) : Reads lane [l.toUInt8] l := by
  have := reads_readByte "lane index" l.toUInt8
  rwa [toNat_small h] at this

theorem emits_v128 {v : ByteArray} (w : String) (h : v.size = 16) :
    Emits (Binary.v128 v w) v.toList := by
  simpa [Binary.v128, h] using emits_bytes v.toList

theorem reads_v128 {v : ByteArray} (w : String) (h : v.size = 16) : Reads (v128 w) v.toList v := by
  have := reads_readBytes w v.toList
  have hl : v.toList.length = 16 := by simp [byteArray_toList, h]
  have hv : (⟨v.toList.toArray⟩ : ByteArray) = v := by simp [byteArray_toList]
  rw [hl, hv] at this
  exact this

/-! ## Non-memory instructions -/

theorem rb_vecUnOp (op : VecUnOp) (h : Binary.vecUnOpCode op ≠ none) :
    InstrRB (.vecUnOp op) := by
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp h
  obtain ⟨h32, hm⟩ :=
    MissAll.get vecUnOp_miss (List.mem_of_find?_eq_some (vecUnOp_readback hc)) hc
  refine rb_simd h32 (imm := []) ?_ fun s => ?_
  · simpa [Binary.instr, Binary.opt, hc] using emits_simd h32
  · simd_skip hm
    simp only [vecUnOp_readback hc]
    exact readsN_pure _

theorem rb_vecBinOp (op : VecBinOp) (h : Binary.vecBinOpCode op ≠ none) :
    InstrRB (.vecBinOp op) := by
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp h
  obtain ⟨h32, hm⟩ :=
    MissAll.get vecBinOp_miss (List.mem_of_find?_eq_some (vecBinOp_readback hc)) hc
  refine rb_simd h32 (imm := []) ?_ fun s => ?_
  · simpa [Binary.instr, Binary.opt, hc] using emits_simd h32
  · simd_skip hm
    simp only [vecBinOp_readback hc]
    exact readsN_pure _

theorem rb_vecTernOp (op : VecTernOp) (h : Binary.vecTernOpCode op ≠ none) :
    InstrRB (.vecTernOp op) := by
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp h
  obtain ⟨h32, hm⟩ :=
    MissAll.get vecTernOp_miss (List.mem_of_find?_eq_some (vecTernOp_readback hc)) hc
  refine rb_simd h32 (imm := []) ?_ fun s => ?_
  · simpa [Binary.instr, Binary.opt, hc] using emits_simd h32
  · simd_skip hm
    simp only [vecTernOp_readback hc]
    exact readsN_pure _

theorem rb_vecTest (op : VecTestOp) (h : Binary.vecTestCode op ≠ none) :
    InstrRB (.vecTest op) := by
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp h
  obtain ⟨h32, hm⟩ :=
    MissAll.get vecTest_miss (List.mem_of_find?_eq_some (vecTest_readback hc)) hc
  refine rb_simd h32 (imm := []) ?_ fun s => ?_
  · simpa [Binary.instr, Binary.opt, hc] using emits_simd h32
  · simd_skip hm
    simp only [vecTest_readback hc]
    exact readsN_pure _

theorem rb_vecShift (op : VecShiftOp) (h : Binary.vecShiftCode op ≠ none) :
    InstrRB (.vecShift op) := by
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp h
  obtain ⟨h32, hm⟩ :=
    MissAll.get vecShift_miss (List.mem_of_find?_eq_some (vecShift_readback hc)) hc
  refine rb_simd h32 (imm := []) ?_ fun s => ?_
  · simpa [Binary.instr, Binary.opt, hc] using emits_simd h32
  · simd_skip hm
    simp only [vecShift_readback hc]
    exact readsN_pure _

theorem rb_vecBitmask (s : VecShape) (h : Binary.vecBitmaskCode s ≠ none) :
    InstrRB (.vecBitmask s) := by
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp h
  have hs : s ∈ shapes := by cases s <;> decide
  obtain ⟨h32, hm⟩ := MissAll.get vecBitmask_miss hs hc
  refine rb_simd h32 (imm := []) ?_ fun _ => ?_
  · simpa [Binary.instr, Binary.opt, hc] using emits_simd h32
  · simd_skip hm
    simp only [ofCode_of_inverts vecBitmask_inverts hs hc]
    exact readsN_pure _

theorem rb_vecSplat (s : VecShape) : InstrRB (.vecSplat s) := by
  obtain ⟨h32, hm, hf⟩ : Binary.vecSplatCode s < 2 ^ 32 ∧
      SimdMiss 8 (Binary.vecSplatCode s) ∧
      shapes.find? (Binary.vecSplatCode · == Binary.vecSplatCode s) = some s := by
    cases s <;> decide
  refine rb_simd h32 (imm := []) ?_ fun _ => ?_
  · simpa [Binary.instr] using emits_simd h32
  · simd_skip hm
    simp only [hf]
    exact readsN_pure _

theorem rb_vecExtract (s : VecShape) (sg : Option Signage) (lane : Nat)
    (h : Binary.vecExtractCode s sg ≠ none) (hl : lane < Binary.laneCount s) :
    InstrRB (.vecExtract s sg lane) := by
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp h
  have hx : (s, sg) ∈ extractOps := by
    cases s <;> rcases sg with _ | _ | _ <;> decide
  obtain ⟨h32, hm⟩ := MissAll.get (code := fun p => Binary.vecExtractCode p.1 p.2)
    (k := 9) (by decide +kernel) hx hc
  have h256 : lane < 256 := by cases s <;> simp [Binary.laneCount] at hl <;> omega
  refine rb_simd h32 (imm := [lane.toUInt8]) ?_ fun _ => ?_
  · simpa [Binary.instr, Binary.opt, hc] using emits_seq (emits_simd h32) (emits_laneIdx hl)
  · simd_skip hm
    simp only [ofCode_of_inverts vecExtract_inverts hx hc]
    exact readsN_bind_nil (readsN_of_reads (reads_lane h256)) (readsN_pure _)

theorem rb_vecReplace (s : VecShape) (lane : Nat) (hl : lane < Binary.laneCount s) :
    InstrRB (.vecReplace s lane) := by
  obtain ⟨h32, hm, hf⟩ : Binary.vecReplaceCode s < 2 ^ 32 ∧
      SimdMiss 10 (Binary.vecReplaceCode s) ∧
      shapes.find? (Binary.vecReplaceCode · == Binary.vecReplaceCode s) = some s := by
    cases s <;> decide
  have h256 : lane < 256 := by cases s <;> simp [Binary.laneCount] at hl <;> omega
  refine rb_simd h32 (imm := [lane.toUInt8]) ?_ fun _ => ?_
  · simpa [Binary.instr] using emits_seq (emits_simd h32) (emits_laneIdx hl)
  · simd_skip hm
    simp only [hf]
    exact readsN_bind_nil (readsN_of_reads (reads_lane h256)) (readsN_pure _)

theorem rb_vecBitselect : InstrRB .vecBitselect := by
  have hm : SimdMiss 7 82 := by decide
  refine rb_simd (c := 82) (by decide) (imm := []) ?_ fun _ => ?_
  · simpa [Binary.instr] using emits_simd (c := 82) (by decide)
  · simd_skip hm
    exact readsN_pure _

theorem rb_vecConst (v : ByteArray) (hv : v.size = 16) : InstrRB (.vecConst v) := by
  have hm : SimdMiss 5 12 := by decide
  refine rb_simd (c := 12) (by decide) (imm := v.toList) ?_ fun _ => ?_
  · simpa [Binary.instr] using emits_seq (emits_simd (c := 12) (by decide))
      (emits_v128 "v128 constant" hv)
  · simd_skip hm
    exact readsN_bind_nil (readsN_of_reads (reads_v128 _ hv)) (readsN_pure _)

theorem rb_vecShuffle (v : ByteArray) (hv : v.size = 16) (hl : ∀ b ∈ v.toList, b.toNat < 32) :
    InstrRB (.vecShuffle v) := by
  have hm : SimdMiss 6 13 := by decide
  have ha : v.toList.all (·.toNat < 32) = true := by simpa using hl
  refine rb_simd (c := 13) (by decide) (imm := v.toList) ?_ fun _ => ?_
  · simpa [Binary.instr, ha] using emits_seq (emits_simd (c := 13) (by decide))
      (emits_seq (emits_v128 "shuffle lane list" hv) emits_pure)
  · simd_skip hm
    exact readsN_bind_nil (readsN_of_reads (reads_v128 _ hv)) (readsN_pure _)

/-! ## Memory instructions -/

/-- The writer's acceptance conditions on a `memarg` (a nonzero power-of-two alignment),
with the bounds under which the reader takes it back: the alignment exponent below 64,
the offset a `u64`, the memory index a `u32`. -/
@[expose] def simdMemArgFits (m : MemArg) (mem : Nat) : Prop :=
  m.align ≠ 0 ∧ 2 ^ Nat.log2 m.align = m.align ∧ Nat.log2 m.align < 64 ∧
    m.offset < 2 ^ 64 ∧ mem < 2 ^ 32

theorem rb_memArg_simd (m : MemArg) (mem : Nat) (h : simdMemArgFits m mem) :
    ∃ bs, Emits (Binary.memArg m mem) bs ∧ Reads memArg bs (mem, m) := by
  obtain ⟨h0, hp, ha, ho, hm⟩ := h
  have hm' : (⟨m.offset, 2 ^ Nat.log2 m.align⟩ : MemArg) = m := by rw [hp]
  by_cases hz : mem = 0
  · subst hz
    refine ⟨uleb (Nat.log2 m.align) ++ uleb m.offset, ?_, ?_⟩
    · have := emits_seq (emits_u32 "alignment" (n := Nat.log2 m.align) (by omega))
        (emits_u64 "memory offset" ho)
      simpa [Binary.memArg, h0, hp] using this
    · unfold memArg
      refine reads_pos_bind fun _ => reads_bind (reads_u32 _ (by omega)) ?_
      simp only
      refine reads_ite_false (by omega) ?_
      refine reads_ite_false (by omega) ?_
      simp only [pure_bind]
      refine reads_bind_nil (reads_u64 _ ho) ?_
      exact reads_pure_eq (by rw [hm'])
  · refine ⟨uleb (Nat.log2 m.align + 64) ++ (uleb mem ++ uleb m.offset), ?_, ?_⟩
    · have := emits_seq (emits_u32 "alignment" (n := Nat.log2 m.align + 64) (by omega))
        (emits_seq (emits_u32 "memory index" hm) (emits_u64 "memory offset" ho))
      simpa [Binary.memArg, h0, hp, hz] using this
    · unfold memArg
      refine reads_pos_bind fun _ => reads_bind (reads_u32 _ (by omega)) ?_
      simp only
      refine reads_ite_false (by omega) ?_
      refine reads_ite_true (by omega) ?_
      refine reads_bind (reads_u32 _ hm) ?_
      simp only [pure_bind, Nat.add_sub_cancel]
      refine reads_bind_nil (reads_u64 _ ho) ?_
      exact reads_pure_eq (by rw [hm'])

theorem rb_vecLoad (mem : Nat) (op : VecLoadOp) (m : MemArg) (h : simdMemArgFits m mem) :
    InstrRB (.vecLoad mem op m) := by
  obtain ⟨bs, e, r⟩ := rb_memArg_simd m mem h
  have h32 : Binary.vecLoadCode op < 2 ^ 32 := by cases op <;> decide
  refine rb_simd h32 (imm := bs) ?_ fun _ => ?_
  · simpa [Binary.instr] using emits_seq (emits_simd h32) e
  · unfold simdInstr
    simp only [vecLoad_readback op]
    exact readsN_bind_nil (readsN_of_reads r) (readsN_pure _)

theorem rb_vecLoadSplat (mem : Nat) (w : LaneWidth) (m : MemArg) (h : simdMemArgFits m mem) :
    InstrRB (.vecLoadSplat mem w m) := by
  obtain ⟨bs, e, r⟩ := rb_memArg_simd m mem h
  obtain ⟨h32, hm, hf⟩ : loadSplatCode w < 2 ^ 32 ∧ SimdMiss 1 (loadSplatCode w) ∧
      LaneWidth.all.find? (loadSplatCode · == loadSplatCode w) = some w := by
    cases w <;> decide
  refine rb_simd h32 (imm := bs) ?_ fun _ => ?_
  · cases w <;> simpa [Binary.instr, loadSplatCode] using emits_seq (emits_simd h32) e
  · simd_skip hm
    simp only [hf]
    exact readsN_bind_nil (readsN_of_reads r) (readsN_pure _)

theorem rb_vecStore (mem : Nat) (m : MemArg) (h : simdMemArgFits m mem) :
    InstrRB (.vecStore mem m) := by
  obtain ⟨bs, e, r⟩ := rb_memArg_simd m mem h
  have hm : SimdMiss 4 11 := by decide
  refine rb_simd (c := 11) (by decide) (imm := bs) ?_ fun _ => ?_
  · simpa [Binary.instr] using emits_seq (emits_simd (c := 11) (by decide)) e
  · simd_skip hm
    exact readsN_bind_nil (readsN_of_reads r) (readsN_pure _)

theorem rb_vecLoadLane (mem : Nat) (w : LaneWidth) (m : MemArg) (lane : Nat)
    (h : simdMemArgFits m mem) (hl : lane < Binary.laneWidthCount w) :
    InstrRB (.vecLoadLane mem w m lane) := by
  obtain ⟨bs, e, r⟩ := rb_memArg_simd m mem h
  obtain ⟨h32, hm, hf⟩ : loadLaneCode w < 2 ^ 32 ∧ SimdMiss 2 (loadLaneCode w) ∧
      LaneWidth.all.find? (loadLaneCode · == loadLaneCode w) = some w := by
    cases w <;> decide
  have h256 : lane < 256 := by cases w <;> simp [Binary.laneWidthCount] at hl <;> omega
  refine rb_simd h32 (imm := bs ++ [lane.toUInt8]) ?_ fun _ => ?_
  · cases w <;> simpa [Binary.instr, loadLaneCode] using
      emits_seq (emits_simd h32) (emits_seq e (emits_laneIdx hl))
  · simd_skip hm
    simp only [hf]
    exact readsN_bind (readsN_of_reads r)
      (readsN_bind_nil (readsN_of_reads (reads_lane h256)) (readsN_pure _))

theorem rb_vecStoreLane (mem : Nat) (w : LaneWidth) (m : MemArg) (lane : Nat)
    (h : simdMemArgFits m mem) (hl : lane < Binary.laneWidthCount w) :
    InstrRB (.vecStoreLane mem w m lane) := by
  obtain ⟨bs, e, r⟩ := rb_memArg_simd m mem h
  obtain ⟨h32, hm, hf⟩ : storeLaneCode w < 2 ^ 32 ∧ SimdMiss 3 (storeLaneCode w) ∧
      LaneWidth.all.find? (storeLaneCode · == storeLaneCode w) = some w := by
    cases w <;> decide
  have h256 : lane < 256 := by cases w <;> simp [Binary.laneWidthCount] at hl <;> omega
  refine rb_simd h32 (imm := bs ++ [lane.toUInt8]) ?_ fun _ => ?_
  · cases w <;> simpa [Binary.instr, storeLaneCode] using
      emits_seq (emits_simd h32) (emits_seq e (emits_laneIdx hl))
  · simd_skip hm
    simp only [hf]
    exact readsN_bind (readsN_of_reads r)
      (readsN_bind_nil (readsN_of_reads (reads_lane h256)) (readsN_pure _))

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode
