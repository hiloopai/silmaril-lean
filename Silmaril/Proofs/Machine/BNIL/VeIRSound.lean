module

public import Silmaril.Proofs.Machine.BNIL.VeIRBuilder
public import Silmaril.Proofs.Machine.BNIL.VeIRMemory

public section

namespace Silmaril.Proofs.Machine.BNIL.VeIRSound

open Silmaril.Machine.BNIL
open VeIRCore

private theorem toNat_of_lt {n : Nat} (h : n < 2^64) : n.toUInt64.toNat = n := by
  change (UInt64.ofNat n).toNat = n
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]

private theorem mask_toNat (w : Width) (v : UInt64) : (mask w.bits v).toNat = v.toNat % 2^w.bits := by
  have bound : 2^w.bits - 1 < 2^64 := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) w.bounded
    have positive : 0 < 2^w.bits := Nat.two_pow_pos _
    omega
  rw [mask, UInt64.toNat_and, toNat_of_lt bound, Nat.and_two_pow_sub_one_eq_mod]

private theorem mask_small (w : Width) (v : UInt64) (h : v.toNat < 2^w.bits) :
    mask w.bits v = v :=
  UInt64.toNat_inj.mp (by rw [mask_toNat, Nat.mod_eq_of_lt h])

theorem veir_nonshift_binop (op : Binary) (w : Width) (a b : UInt64)
    (hcmp : op.comparison = false) (hshift : (VeIR.opcode op).isShift = false) :
    evalBin (VeIR.opcode op) w a b = .ok (evalBinary op w.bits a b) := by
  cases op <;> simp_all [Binary.comparison, VeIR.opcode, BinOp.isShift, evalBin, evalBinary]

theorem veir_icmp_sound (op : Binary) (w : Width) (a b : UInt64)
    (hcmp : op.comparison = true) :
    truth (evalPred (VeIR.predicate op) w a b) = evalBinary op w.bits a b := by
  cases op <;> first | rfl | cases hcmp

/-- The primitive unsigned and signed extensions and truncation agree with
    the source cast on an already-evaluated canonical operand. -/
theorem veir_cast_sound (s : VeIRCore.State) (kind : Cast) (arg : Ref)
    (src dst : Width) (v : UInt64) (read : s.integer src arg = .ok v)
    (canonical : v.toNat < 2^src.bits)
    (direction : match kind with | .trunc => dst.bits < src.bits | _ => src.bits < dst.bits) :
    evalOp s (match kind with
        | .trunc => .trunc src dst arg
        | .zext => .zext src dst arg
        | .sext => .sext src dst arg) =
      .ok (.int dst (mask dst.bits (match kind with | .sext => signExtend src.bits v | _ => v)), s) := by
  cases kind with
  | zext =>
    have grow : src.bits < dst.bits := direction
    have fits := Nat.lt_of_lt_of_le canonical (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt grow))
    simp [evalOp, read, grow, mask_small dst v fits, bind, Except.bind] <;> rfl
  | sext =>
    have grow : src.bits < dst.bits := direction
    simp [evalOp, read, grow, bind, Except.bind] <;> rfl
  | trunc =>
    have shrink : dst.bits < src.bits := direction
    simp [evalOp, read, shrink, bind, Except.bind] <;> rfl

theorem llvm_shift_ub (op : BinOp) (w : Width) (a b : UInt64)
    (hop : op.isShift = true) (hcount : w.bits ≤ b.toNat) :
    evalBin op w a b = .error "LLVM shift UB" := by
  simp [evalBin, hop, hcount]

theorem veir_shift_fast_safe (op : BinOp) (w rw : Width) (a b : UInt64)
    (hfast : VeIR.shortShift rw.bits w.bits = true) :
    ∃ v, evalBin op w a (mask rw.bits b) = .ok v := by
  have hp : 2^rw.bits ≤ w.bits := by
    simpa [VeIR.shortShift, Nat.shiftLeft_eq] using (Bool.and_eq_true_iff.mp hfast).2
  have hc : (mask rw.bits b).toNat < w.bits := by
    rw [mask_toNat]
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) hp
  simp [evalBin, Nat.not_le_of_lt hc]

/-- The fast path passes its canonical count unchanged to the LLVM operation. -/
theorem veir_shift_fast_sound (op : Binary) (w rw : Width) (a b : UInt64)
    (hop : op = .shl ∨ op = .lshr ∨ op = .ashr)
    (hfast : VeIR.shortShift rw.bits w.bits = true) :
    evalBin (VeIR.opcode op) w a (mask rw.bits b) = .ok (shift op w.bits a (mask rw.bits b)) := by
  have hp : 2^rw.bits ≤ w.bits := by
    simpa [Nat.shiftLeft_eq] using (Bool.and_eq_true_iff.mp hfast).2
  have hc : ¬w.bits ≤ (mask rw.bits b).toNat := by
    rw [mask_toNat]
    exact Nat.not_le_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) hp)
  rcases hop with rfl | rfl | rfl <;> simp [evalBin, shift, VeIR.opcode, BinOp.isShift, hc]

/-- The slow path selects zero for an out-of-range count before truncating the
    count to the operation width. The shift itself succeeds in both cases. -/
theorem veir_shift_guarded_safe (op : BinOp) (w : Width) (a count : UInt64) :
    let inRange := evalPred .ult w64 count w.bits.toUInt64
    let safe := if inRange then count else 0
    mask w.bits safe = safe ∧ (∃ v, evalBin op w a safe = .ok v) := by
  have hw : w.bits < 2^64 := by have := w.bounded; omega
  have bound : (if evalPred .ult w64 count w.bits.toUInt64 then count else 0).toNat < w.bits := by
    simp only [evalPred, UInt64.lt_iff_toNat_lt, toNat_of_lt hw]
    split
    · exact of_decide_eq_true (by assumption)
    · simpa using w.positive
  have powBound : w.bits ≤ 2^w.bits := by
    induction w.bits with
    | zero => simp
    | succ n ih =>
      have : 0 < 2^n := Nat.two_pow_pos _
      rw [Nat.pow_succ]
      omega
  exact ⟨mask_small _ _ (Nat.lt_of_lt_of_le bound powBound), by
    simp [evalBin, Nat.not_le_of_lt bound]⟩

private theorem sign_bit64 (v : UInt64) : decide (v.toInt64 < 0) = v.toNat.testBit 63 := by
  simp only [Int64.lt_iff_toInt_lt, Int64.toInt_zero]
  change decide (v.toInt64.toBitVec.toInt < 0) = _
  rw [UInt64.toBitVec_toInt64, ← BitVec.msb_eq_toInt, BitVec.msb_eq_getLsbD_last]
  rfl

private theorem not_top_bit (x : UInt64) : (~~~x).toNat.testBit 63 = !x.toNat.testBit 63 := by
  simp only [← UInt64.toNat_toBitVec]
  change (~~~x).toBitVec.getLsbD 63 = !x.toBitVec.getLsbD 63
  rw [UInt64.toBitVec_not, BitVec.getLsbD_not]
  rfl

private theorem signExtend_zero (w : Width) : signExtend w.bits 0 = 0 := by
  simp [signExtend]

private theorem signed_negative (w : Width) (a : UInt64) (h : a.toNat < 2^w.bits) :
    evalPred .slt w a 0 = a.toNat.testBit (w.bits - 1) := by
  change decide ((signExtend w.bits a).toInt64 < (signExtend w.bits 0).toInt64) = _
  rw [signExtend_zero, show (0 : UInt64).toInt64 = 0 from rfl, sign_bit64]
  by_cases h64 : w.bits = 64
  · have hmask : mask 64 (~~~(0 : UInt64)) = ~~~(0 : UInt64) := by
      exact mask_small w64 _ (UInt64.toNat_lt _)
    rw [h64, signExtend, hmask]
    split <;> simp
  have hp : w.bits ≤ 63 := by have := w.bounded; omega
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hp
  have ha : a.toNat.testBit 63 = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h hpow)
  have hm : (mask w.bits (~~~(0 : UInt64))).toNat.testBit 63 = false := by
    apply Nat.testBit_lt_two_pow
    rw [mask_toNat]
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) hpow
  cases ht : a.toNat.testBit (w.bits - 1) <;>
    simp only [signExtend, ht, Bool.false_eq_true, ite_false, ite_true, UInt64.toNat_or,
      Nat.testBit_or, ha, not_top_bit, hm, Bool.not_false, Bool.false_or]

/-- Recombine the slow path's checked LLVM shift with its overshift result.
    The count corresponds to the zero-extended right operand. -/
theorem veir_shift_guarded_sound (op : Binary) (w : Width) (a count : UInt64)
    (hop : op = .shl ∨ op = .lshr ∨ op = .ashr) (ha : a.toNat < 2^w.bits) :
    let inRange := evalPred .ult w64 count w.bits.toUInt64
    let safe := mask w.bits (if inRange then count else 0)
    let overshift := if VeIR.opcode op = .ashr ∧ evalPred .slt w a 0 = true then
      mask w.bits (~~~0) else 0
    (evalBin (VeIR.opcode op) w a safe).map (fun v => if inRange then v else overshift) =
      .ok (shift op w.bits a count) := by
  have hw : w.bits < 2^64 := by have := w.bounded; omega
  have hs := (veir_shift_guarded_safe (VeIR.opcode op) w a count).1
  dsimp only at hs ⊢
  rw [hs]
  have hr : evalPred .ult w64 count w.bits.toUInt64 = decide (count.toNat < w.bits) := by
    simp only [evalPred, UInt64.lt_iff_toNat_lt, toNat_of_lt hw]
  rw [hr]
  by_cases hc : count.toNat < w.bits
  · have hnot := Nat.not_le_of_lt hc
    rcases hop with rfl | rfl | rfl <;>
      simp [VeIR.opcode, evalBin, BinOp.isShift, shift, hc, hnot, Except.map]
  · have hle := Nat.le_of_not_gt hc
    have sign := signed_negative w a ha
    have shl : (Binary.shl == Binary.ashr) = false := rfl
    have lshr : (Binary.lshr == Binary.ashr) = false := rfl
    have ashr : (Binary.ashr == Binary.ashr) = true := rfl
    rcases hop with rfl | rfl | rfl <;>
      simp [VeIR.opcode, evalBin, BinOp.isShift, shift, hc, hle, Nat.not_le_of_lt w.positive,
        Except.map, sign, shl, lshr, ashr]

/-- The three unsigned i64 comparisons in the region dispatch code accept
    exactly the accesses contained in the region. -/
theorem veir_regionDispatch_iff_contains (r : MemRegion) (addr : UInt64) (width : Nat)
    (sizeBound : r.size < 2^64) (widthBound : width < 2^64) :
    (evalPred .uge w64 addr r.base &&
      (evalPred .ule w64 width.toUInt64 r.size.toUInt64 &&
        evalPred .ule w64 (addr - r.base) (r.size.toUInt64 - width.toUInt64))) =
      r.contains addr width := by
  have widthNat := toNat_of_lt widthBound
  have sizeNat := toNat_of_lt sizeBound
  apply Bool.eq_iff_iff.mpr
  simp only [evalPred, MemRegion.contains, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨present, fits, offset⟩
    have limit := UInt64.toNat_sub_of_le _ _ fits
    rw [UInt64.le_iff_toNat_le, limit, widthNat, sizeNat] at offset
    rw [UInt64.le_iff_toNat_le, widthNat, sizeNat] at fits
    exact ⟨present, by omega⟩
  · rintro ⟨present, fits⟩
    have wle : width.toUInt64 ≤ r.size.toUInt64 := by
      rw [UInt64.le_iff_toNat_le, widthNat, sizeNat]
      omega
    refine ⟨present, wle, ?_⟩
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ wle, widthNat, sizeNat]
    omega

/-- Pairwise nonoverlap ensures that a nonempty access selects at most one
    region, irrespective of the order of the region dispatch chain. -/
theorem veir_unique_region (layout : MemoryLayout) (addr : UInt64) (width i j : Nat)
    (valid : layout.valid = true) (pos : 0 < width)
    (hi : i < layout.regions.length) (hj : j < layout.regions.length)
    (ci : layout.regions[i].contains addr width = true)
    (cj : layout.regions[j].contains addr width = true) : i = j := by
  have ordered (a b : Nat) (ha : a < layout.regions.length) (hb : b < layout.regions.length)
      (h : a < b) (ca : layout.regions[a].contains addr width = true)
      (cb : layout.regions[b].contains addr width = true) : False := by
    have zs : (layout.regions[a], a) ∈ layout.regions.zipIdx := by
      apply List.mem_iff_getElem?.mpr
      exact ⟨a, by simp [List.getElem?_zipIdx, List.getElem?_eq_getElem ha]⟩
    have bs : layout.regions[b] ∈ layout.regions.drop (a + 1) := by
      apply List.mem_iff_getElem?.mpr
      exact ⟨b - (a + 1), by
        rw [List.getElem?_drop, show a + 1 + (b - (a + 1)) = b by omega,
          List.getElem?_eq_getElem hb]⟩
    have checks := (Bool.and_eq_true_iff.mp valid).2
    have check := List.all_eq_true.mp (List.all_eq_true.mp checks _ zs) _ bs
    simp only [Bool.or_eq_true, decide_eq_true_eq] at check
    simp only [MemRegion.contains, Bool.and_eq_true, decide_eq_true_eq] at ca cb
    obtain ⟨alo, ahi⟩ := ca
    obtain ⟨blo, bhi⟩ := cb
    rw [UInt64.toNat_sub_of_le _ _ alo] at ahi
    rw [UInt64.toNat_sub_of_le _ _ blo] at bhi
    replace alo := UInt64.le_iff_toNat_le.mp alo
    replace blo := UInt64.le_iff_toNat_le.mp blo
    rcases check with h₁ | h₂ <;> omega
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · exact False.elim (ordered i j hi hj lt ci cj)
  · exact eq
  · exact False.elim (ordered j i hj hi gt cj ci)

/-- Once the comparison succeeds, the region offset and the end of the
    access are both within the corresponding flat initialization allocation. -/
theorem veir_flat_offset (r : MemRegion) (addr : UInt64) (width before total : Nat)
    (hpos : 0 < width) (hregion : r.contains addr width = true)
    (htotal : before + r.size ≤ total) (hbound : total < 2^64) :
    let off := (addr - r.base).toNat
    (before.toUInt64 + (addr - r.base)).toNat = before + off ∧
    before + off < total ∧ before + off + width ≤ total := by
  simp only [MemRegion.contains, Bool.and_eq_true, decide_eq_true_eq] at hregion
  obtain ⟨_, hregion⟩ := hregion
  have hbefore : before < 2^64 := by omega
  have hoff : before + (addr - r.base).toNat < 2^64 := by omega
  dsimp only
  rw [UInt64.toNat_add, toNat_of_lt hbefore, Nat.mod_eq_of_lt hoff]
  exact ⟨rfl, by omega, by omega⟩

theorem veir_memory_shift_safe (endian : Endian) (width index : Nat)
    (hwidth : width ≤ 8) (hindex : index < width) : byteShift endian width index < 64 := by
  cases endian <;> simp [byteShift] <;> omega

/-- A store's byte shift is itself in range and recovers the BNIL byte at
    that offset. This is the scalar operation in the emitted store loop. -/
theorem veir_store_byte (endian : Endian) (width index : Nat) (value : UInt64)
    (hwidth : width ≤ 8) (hindex : index < width) :
    (evalBin .lshr w64 value (byteShift endian width index).toUInt64).map UInt64.toUInt8 =
      .ok (byteAt endian width index value) := by
  have bound := veir_memory_shift_safe endian width index hwidth hindex
  have h64 : byteShift endian width index < 2^64 := by omega
  simp [evalBin, BinOp.isShift, byteAt, w64, toNat_of_lt h64, Nat.not_le_of_lt bound, Except.map]

/-- The corresponding load-loop shift and accumulation preserve the exact
    fixed-width byte contribution, in either endian order. -/
theorem veir_load_byte (endian : Endian) (width index : Nat) (byte : UInt8) (accum : UInt64)
    (hwidth : width ≤ 8) (hindex : index < width) :
    (do
      let bits ← evalBin .shl w64 byte.toUInt64 (byteShift endian width index).toUInt64
      evalBin .or w64 accum bits) =
      .ok (accum ||| (byte.toUInt64 <<< (byteShift endian width index).toUInt64)) := by
  have bound := veir_memory_shift_safe endian width index hwidth hindex
  have h64 : byteShift endian width index < 2^64 := by omega
  have all (v : UInt64) : mask 64 v = v := mask_small w64 v (UInt64.toNat_lt v)
  simp [evalBin, BinOp.isShift, toNat_of_lt h64, w64, Nat.not_le_of_lt bound, all, bind, Except.bind]

/-- Every trace triple written after the capacity guard fits in the trace allocation. -/
theorem veir_trace_index_bound (count capacity field : Nat)
    (room : count < capacity) (fieldBound : field < 3) : 3 * count + field < 3 * capacity := by
  omega

private theorem header_toNat (i width : Nat) (op : MemOp)
    (hi : i < 2^55) (hw : width ≤ 8) :
    ((i.toUInt64 <<< 9) ||| ((op.code <<< 8) ||| width.toUInt64)).toNat =
      i * 512 + op.code.toNat * 256 + width := by
  have hi64 : i < 2^64 := by omega
  have hw64 : width < 2^64 := by omega
  have hop : op.code.toNat ≤ 1 := by cases op <;> decide
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, toNat_of_lt hi64, toNat_of_lt hw64]
  have leftFits : i <<< 9 < 2^64 := by rw [Nat.shiftLeft_eq]; omega
  have opFits : op.code.toNat <<< 8 < 2^64 := by rw [Nat.shiftLeft_eq]; omega
  change ((i <<< 9) % 2^64) ||| (((op.code.toNat <<< 8) % 2^64) ||| width) = _
  rw [Nat.mod_eq_of_lt leftFits, Nat.mod_eq_of_lt opFits]
  rw [← Nat.shiftLeft_add_eq_or_of_lt (show width < 2^8 by omega)]
  have lowFits : op.code.toNat <<< 8 + width < 2^9 := by rw [Nat.shiftLeft_eq]; omega
  rw [← Nat.shiftLeft_add_eq_or_of_lt lowFits, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  omega

/-- The three-word trace record reconstructs the invocation tag, operation,
    width, address, and payload. The wire stores the invocation index so it
    does not have to truncate the caller-supplied tag. -/
theorem veir_decode_emitted_event (calls : List Invocation) (i width : Nat) (op : MemOp)
    (inv : Invocation) (addr value : UInt64)
    (installed : calls.toArray[i]? = some inv) (hi : i < 2^55) (hw : 0 < width ∧ width ≤ 8) :
    decodeEvent calls.toArray ((i.toUInt64 <<< 9) ||| ((op.code <<< 8) ||| width.toUInt64)) addr value =
      .ok ⟨inv.tag, op, addr, width, value⟩ := by
  let header : UInt64 := (i.toUInt64 <<< 9) ||| ((op.code <<< 8) ||| width.toUInt64)
  have packed : header.toNat = i * 512 + op.code.toNat * 256 + width := header_toNat i width op hi hw.2
  have hop : op.code.toNat ≤ 1 := by cases op <;> decide
  have callIndex : (header >>> 9).toNat = i := by
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, packed]
    change (i * 512 + op.code.toNat * 256 + width) / 512 = i
    omega
  have operand : (((header >>> 8) &&& 1) : UInt64).toNat = op.code.toNat := by
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, packed]
    change ((i * 512 + op.code.toNat * 256 + width) / 256) &&& 1 = op.code.toNat
    rw [Nat.and_one_is_mod]
    omega
  have valWidth : (header &&& 255).toNat = width := by
    rw [UInt64.toNat_and, packed]
    change (i * 512 + op.code.toNat * 256 + width) &&& (2^8 - 1) = width
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega
  have opField : (header >>> 8) &&& 1 = op.code := UInt64.toNat_inj.mp operand
  change decodeEvent calls.toArray header addr value = _
  cases op <;> simp [decodeEvent, callIndex, installed, valWidth, opField, hw, MemOp.code,
    pure, Except.pure]

/-- Each snapshot cell is either an initialized byte or the sentinel 256. -/
@[expose] def snapshotWord : Option UInt8 → UInt64
  | none => 256
  | some byte => byte.toUInt64

private theorem decode_snapshotWord (byte : Option UInt8) : decodeByte (snapshotWord byte) = .ok byte := by
  cases byte with
  | none => rfl
  | some byte =>
    have bound := UInt8.toNat_lt byte
    have fits : byte.toUInt64 ≤ 255 := by
      rw [UInt64.le_iff_toNat_le, UInt8.toNat_toUInt64]
      change byte.toNat ≤ 255
      omega
    have nonSentinel : byte.toUInt64 ≠ 256 := by
      intro eq
      have n := congrArg UInt64.toNat eq
      rw [UInt8.toNat_toUInt64] at n
      change byte.toNat = 256 at n
      omega
    have narrow : byte.toUInt64.toUInt8 = byte := by
      apply UInt8.toNat_inj.mp
      simp
    simp [snapshotWord, decodeByte, nonSentinel, fits, narrow]

private theorem mapM_pointwise_ok {α β : Type} (xs : List α) (f : α → Except String β) (g : α → β)
    (h : ∀ x ∈ xs, f x = .ok (g x)) : xs.mapM f = .ok (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    rw [List.mapM_cons, h x List.mem_cons_self, ih (fun y mem => h y (List.mem_cons_of_mem _ mem))]
    rfl

/-- The return-wire invariant at the exit block. Unused trace cells do not
    constrain decoding. Each used header has a witness for its invocation
    index, which determines the full-width event tag. -/
structure WireMatches (layout : MemoryLayout) (calls : List Invocation) (capacity : Nat)
    (wire : List UInt64) (trapped : Bool) (returns : Array UInt64)
    (snapshot : List (Option UInt8)) (trace : Array MemEvent) : Prop where
  length : wire.length = 1 + calls.length + layout.totalSize + 1 + 3 * capacity
  flag : wire.toArray[0]! = truth trapped
  results : wire.toArray.extract 1 (1 + calls.length) = returns
  bytes : (wire.toArray.extract (1 + calls.length) (1 + calls.length + layout.totalSize)).toList =
    snapshot.map snapshotWord
  count : wire.toArray[1 + calls.length + layout.totalSize]!.toNat = trace.size
  fits : trace.size ≤ capacity
  events : ∀ n < trace.size,
    let offset := 1 + calls.length + layout.totalSize + 1 + 3 * n
    let event := trace[n]!
    ∃ (i : Nat) (inv : Invocation), calls.toArray[i]? = some inv ∧ i < 2^55 ∧ event.tag = inv.tag ∧
      0 < event.width ∧ event.width ≤ 8 ∧
      wire.toArray[offset]! = ((i.toUInt64 <<< 9) ||| ((event.op.code <<< 8) ||| event.width.toUInt64)) ∧
      wire.toArray[offset + 1]! = event.addr ∧ wire.toArray[offset + 2]! = event.value

/-- Decode a wire satisfying the exit invariant into the corresponding source
    observations. Each trace record is decoded in order. -/
theorem veir_decodeWire_of_matches (layout : MemoryLayout) (calls : List Invocation) (capacity : Nat)
    (wire : List UInt64) (trapped : Bool) (returns : Array UInt64)
    (snapshot : List (Option UInt8)) (trace : Array MemEvent)
    (h : WireMatches layout calls capacity wire trapped returns snapshot trace) :
    decodeWire layout calls capacity wire = .ok (trapped, returns, snapshot, trace) := by
  let offset := 1 + calls.length + layout.totalSize + 1
  let eventAt := fun n : Nat =>
    decodeEvent calls.toArray wire.toArray[offset + 3 * n]!
      wire.toArray[offset + 3 * n + 1]! wire.toArray[offset + 3 * n + 2]!
  have perEvent (n : Nat) (mem : n ∈ List.range trace.size) : eventAt n = .ok trace[n]! := by
    obtain ⟨i, inv, installed, bound, tag, pos, width, header, addr, value⟩ := h.events n (List.mem_range.mp mem)
    dsimp only [eventAt]
    rw [header, addr, value, veir_decode_emitted_event calls _ _ _ inv _ _ installed bound ⟨pos, width⟩]
    cases eventEq : trace[n]! with
    | mk _ _ _ _ _ => simp_all only
  have collected : (Array.range trace.size).mapM eventAt = .ok trace := by
    rw [Array.mapM_eq_mapM_toList, Array.toList_range, mapM_pointwise_ok _ _ (fun n => trace[n]!) perEvent]
    have ext : ((List.range trace.size).map (fun n => trace[n]!)).toArray = trace := by
      apply Array.ext (by simp)
      intro i left right
      simp [getElem!_pos trace i right]
    change Except.ok (((List.range trace.size).map (fun n => trace[n]!)).toArray) = _
    rw [ext]
  have bytes : (snapshot.map snapshotWord).mapM decodeByte = .ok snapshot := by
    rw [List.mapM_map, mapM_pointwise_ok _ (decodeByte ∘ snapshotWord) id (fun x _ => decode_snapshotWord x), List.map_id]
  have len : wire.toArray.size = offset + 3 * capacity := h.length
  have cutoff : truth trapped ≤ 1 := by cases trapped <;> decide
  have flag : (truth trapped != 0) = trapped := by cases trapped <;> decide
  have events := collected
  dsimp only [eventAt, offset] at events len
  unfold decodeWire
  dsimp only
  rw [len, h.flag, h.results, h.bytes, h.count]
  simp only [beq_self_eq_true, ite_true, cutoff, bytes, h.fits, events, flag, bind, Except.bind, pure, Except.pure]

theorem veir_dispatchTree_sound (resumes : Array String) (lo hi : Nat) (key : UInt64)
    (hlo : lo ≤ key.toNat) (hhi : key.toNat < hi) (hsize : hi ≤ resumes.size)
    (h64 : hi < 2^64) :
    (VeIR.Dispatch.build resumes lo hi).route key = resumes[key.toNat]?.getD "trap" := by
  rw [VeIR.Dispatch.build]
  split
  · rename_i h
    rw [VeIR.Dispatch.route, show lo = key.toNat by omega]
  · rename_i h
    let mid := (lo + hi) / 2
    have hmid : (lo + hi) / 2 < 2^64 := by omega
    simp only [VeIR.Dispatch.route, evalPred, UInt64.lt_iff_toNat_lt, toNat_of_lt hmid]
    by_cases hkey : key.toNat < mid
    · have h₁ := veir_dispatchTree_sound resumes lo mid key hlo hkey (by dsimp [mid]; omega) hmid
      simpa [mid, hkey] using h₁
    · have h₂ := veir_dispatchTree_sound resumes mid hi key (by omega) hhi hsize h64
      simpa [mid, hkey] using h₂
termination_by hi - lo
decreasing_by all_goals omega

private theorem insertBlock_result (blocks : Blocks) (b : VeIRCore.Block) (out : Blocks)
    (h : insertBlock blocks b = .ok out) : blocks[b.label]? = none ∧ out = blocks.insert b.label b := by
  unfold insertBlock at h
  rw [Std.HashMap.contains_eq_isSome_getElem?] at h
  cases looked : blocks[b.label]? with
  | none =>
    rw [looked] at h
    exact ⟨rfl, (Except.ok.inj h).symm⟩
  | some b' =>
    rw [looked] at h
    change Except.error _ = Except.ok _ at h
    contradiction

private theorem insertBlock_fresh (blocks : Blocks) (b : VeIRCore.Block) (h : blocks[b.label]? = none) :
    insertBlock blocks b = .ok (blocks.insert b.label b) := by
  unfold insertBlock
  rw [Std.HashMap.contains_eq_isSome_getElem?, h]
  rfl

private theorem foldBlocks_preserves (input out : Blocks) (todo : List VeIRCore.Block) (name : String) (b : VeIRCore.Block)
    (lookup : input[name]? = some b) (h : todo.foldlM insertBlock input = .ok out) :
    out[name]? = some b := by
  induction todo generalizing input with
  | nil =>
    have equal : input = out := Except.ok.inj h
    subst out
    exact lookup
  | cons first rest ih =>
    rw [List.foldlM_cons] at h
    cases q : insertBlock input first with
    | error msg => simp [q, bind, Except.bind] at h
    | ok next =>
      obtain ⟨empty, rfl⟩ := insertBlock_result _ _ _ q
      have ne : first.label ≠ name := by
        intro he
        rw [he, lookup] at empty
        contradiction
      apply ih (input.insert first.label first)
      · simp [Std.HashMap.getElem?_insert, ne, lookup]
      · simpa [q, bind, Except.bind] using h

private theorem foldBlocks_member (input out : Blocks) (todo : List VeIRCore.Block) (b : VeIRCore.Block)
    (mem : b ∈ todo) (h : todo.foldlM insertBlock input = .ok out) :
    out[b.label]? = some b := by
  induction todo generalizing input with
  | nil => contradiction
  | cons first rest ih =>
    rw [List.foldlM_cons] at h
    cases q : insertBlock input first with
    | error msg => simp [q, bind, Except.bind] at h
    | ok next =>
      have cont : rest.foldlM insertBlock next = .ok out := by
        simpa [q, bind, Except.bind] using h
      rcases List.mem_cons.mp mem with rfl | hmem
      · obtain ⟨_, rfl⟩ := insertBlock_result _ _ _ q
        exact foldBlocks_preserves _ _ _ _ _ (by simp) cont
      · exact ih next hmem cont

private theorem foldBlocks_none (input out : Blocks) (todo : List VeIRCore.Block) (key : String)
    (lookup : input[key]? = none) (absent : key ∉ todo.map (·.label))
    (h : todo.foldlM insertBlock input = .ok out) : out[key]? = none := by
  induction todo generalizing input with
  | nil =>
    have equal : input = out := Except.ok.inj h
    subst out
    exact lookup
  | cons first rest ih =>
    rw [List.foldlM_cons] at h
    cases q : insertBlock input first with
    | error msg => simp [q, bind, Except.bind] at h
    | ok next =>
      obtain ⟨_, rfl⟩ := insertBlock_result _ _ _ q
      have ne : first.label ≠ key := fun he => absent (by simp [he])
      apply ih (input.insert first.label first)
      · simp [Std.HashMap.getElem?_insert, ne, lookup]
      · exact fun hmem => absent (by simp [hmem])
      · simpa [q, bind, Except.bind] using h

private theorem foldBlocks_success (input : Blocks) (todo : List VeIRCore.Block)
    (unique : (todo.map (·.label)).Nodup)
    (unused : ∀ b ∈ todo, input[b.label]? = none) :
    ∃ out, todo.foldlM insertBlock input = .ok out := by
  induction todo generalizing input with
  | nil => exact ⟨input, rfl⟩
  | cons first rest ih =>
    obtain ⟨ne, tail⟩ := List.nodup_cons.mp unique
    have avail (b : VeIRCore.Block) (mem : b ∈ rest) : (input.insert first.label first)[b.label]? = none := by
      have different : first.label ≠ b.label := by
        intro h
        exact ne (List.mem_map.mpr ⟨b, mem, h.symm⟩)
      simp [Std.HashMap.getElem?_insert, different, unused b (List.mem_cons_of_mem _ mem)]
    obtain ⟨out, builds⟩ := ih (input.insert first.label first) tail avail
    have firstFree := unused first List.mem_cons_self
    exact ⟨out, by simp [List.foldlM_cons, insertBlock_fresh _ _ firstFree, builds, bind, Except.bind]⟩

private theorem foldBlocks_old_unused (input out : Blocks) (todo : List VeIRCore.Block) (name : String) (b : VeIRCore.Block)
    (lookup : input[name]? = some b) (h : todo.foldlM insertBlock input = .ok out) :
    name ∉ todo.map (·.label) := by
  induction todo generalizing input with
  | nil => simp
  | cons first rest ih =>
    rw [List.foldlM_cons] at h
    cases q : insertBlock input first with
    | error msg => simp [q, bind, Except.bind] at h
    | ok next =>
      obtain ⟨empty, rfl⟩ := insertBlock_result _ _ _ q
      have ne : first.label ≠ name := by
        intro he
        rw [he, lookup] at empty
        contradiction
      have keep : (input.insert first.label first)[name]? = some b := by
        simp [Std.HashMap.getElem?_insert, ne, lookup]
      exact fun hmem => (List.mem_cons.mp hmem).elim (fun eq => ne eq.symm)
        (ih _ keep (by simpa [q, bind, Except.bind] using h))

private theorem foldBlocks_unique (input out : Blocks) (todo : List VeIRCore.Block)
    (h : todo.foldlM insertBlock input = .ok out) : (todo.map (·.label)).Nodup := by
  induction todo generalizing input with
  | nil => simp
  | cons first rest ih =>
    rw [List.foldlM_cons] at h
    cases q : insertBlock input first with
    | error msg => simp [q, bind, Except.bind] at h
    | ok next =>
      obtain ⟨_, rfl⟩ := insertBlock_result _ _ _ q
      have cont := (show rest.foldlM insertBlock (input.insert first.label first) = .ok out by
        simpa [q, bind, Except.bind] using h)
      exact List.nodup_cons.mpr ⟨foldBlocks_old_unused _ _ _ _ first (by simp) cont, ih _ cont⟩

/-- Successful construction of the interpreter's block map implies unique
    labels. Every original block keeps its body and terminator. -/
theorem veir_buildBlockMap_sound (source : Array VeIRCore.Block) (out : Blocks)
    (h : buildBlockMap source = .ok out) :
    (source.toList.map (·.label)).Nodup ∧
    (∀ b ∈ source.toList, out[b.label]? = some b) ∧
    (∀ name ∉ source.toList.map (·.label), out[name]? = none) :=
  ⟨foldBlocks_unique {} _ _ h, fun b mem => foldBlocks_member {} _ _ b mem h,
    fun name absent => foldBlocks_none {} _ _ name (by simp) absent h⟩

theorem veir_buildBlockMap_complete (source : Array VeIRCore.Block)
    (unique : (source.toList.map (·.label)).Nodup) :
    ∃ out, buildBlockMap source = .ok out :=
  foldBlocks_success {} _ unique (fun _ _ => by simp)

private theorem insertDefinition_fresh {seen out : Std.HashSet String} {name : String}
    (added : insertDefinition seen name = .ok out) : name ∉ seen ∧ out = seen.insert name := by
  by_cases duplicate : name ∈ seen
  · simp [insertDefinition, duplicate] at added
  · exact ⟨duplicate, (by simpa [insertDefinition, duplicate, eq_comm] using added)⟩

private theorem foldDefinitions_sound (names : List String) (seen out : Std.HashSet String)
    (added : names.foldlM insertDefinition seen = .ok out) :
    names.Nodup ∧ ∀ name ∈ names, name ∉ seen := by
  induction names generalizing seen with
  | nil => simp
  | cons first rest ih =>
    rw [List.foldlM_cons] at added
    cases addedFirst : insertDefinition seen first with
    | error msg => simp [addedFirst, bind, Except.bind] at added
    | ok next =>
      obtain ⟨fresh, rfl⟩ := insertDefinition_fresh addedFirst
      obtain ⟨unique, unused⟩ := ih _ (by simpa [addedFirst, bind, Except.bind] using added)
      refine ⟨List.nodup_cons.mpr ⟨fun mem => unused first mem Std.HashSet.mem_insert_self, unique⟩, ?_⟩
      intro name mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact fresh
      · exact fun used => unused name later (Std.HashSet.mem_insert.mpr (.inr used))

theorem veir_checkDefinitions_sound (blocks : Array VeIRCore.Block) (out : Std.HashSet String)
    (checked : checkDefinitions blocks = .ok out) :
    (blocks.toList.flatMap VeIRCore.Block.definitions).Nodup :=
  (foldDefinitions_sound _ _ _ checked).1

private theorem except_bind_ok {α β : Type} {x : Except String α} {k : α → Except String β} {y : β}
    (h : (x >>= k) = .ok y) : ∃ v, x = .ok v ∧ k v = .ok y := by
  cases x with
  | error msg => cases h
  | ok v => exact ⟨v, rfl, h⟩

private theorem mask_bound (bits : Nat) (v : UInt64) : (mask bits v).toNat < 2^bits := by
  by_cases positive : 0 < bits
  · by_cases small : bits ≤ 64
    · rw [mask_toNat ⟨bits, positive, small⟩ v]
      exact Nat.mod_lt _ (Nat.two_pow_pos _)
    · exact Nat.lt_of_lt_of_le (UInt64.toNat_lt _) (Nat.pow_le_pow_right (by decide) (by omega))
  · have zero : bits = 0 := by omega
    subst bits
    simp [mask]

private theorem rightShift_bound {bits : Nat} {a : UInt64} (b : UInt64) (fits : a.toNat < 2^bits) :
    (a >>> b).toNat < 2^bits := by
  rw [UInt64.toNat_shiftRight]
  exact Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) fits

private theorem shift_bound (op : Binary) (width : Nat) (a b : UInt64) (fits : a.toNat < 2^width) :
    (shift op width a b).toNat < 2^width := by
  unfold shift
  split
  · split
    · exact mask_bound _ _
    · exact Nat.two_pow_pos _
  · cases op <;> first | exact mask_bound _ _ | exact rightShift_bound _ fits

private theorem truth_bound (bit : Bool) : (truth bit).toNat < 2^1 := by cases bit <;> decide

private theorem binary_bound (op : Binary) (width : Nat) (a b : UInt64)
    (left : a.toNat < 2^width)
    (right : (op == .shl || op == .lshr || op == .ashr) = false → b.toNat < 2^width) :
    (evalBinary op width a b).toNat < 2^(if op.comparison then 1 else width) := by
  cases op
  case add | sub => exact mask_bound _ _
  case shl | lshr | ashr => exact shift_bound _ _ _ _ left
  case and =>
    change (a &&& b).toNat < 2^width
    rw [UInt64.toNat_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_left left
  case or =>
    change (a ||| b).toNat < 2^width
    rw [UInt64.toNat_or]
    exact Nat.or_lt_two_pow left (right rfl)
  case xor =>
    change (a ^^^ b).toNat < 2^width
    rw [UInt64.toNat_xor]
    exact Nat.xor_lt_two_pow left (right rfl)
  all_goals exact truth_bound _

/-- Successful source evaluation gives the canonical unsigned representative
    at the expression's own width, including narrow shift counts. -/
theorem veir_source_eval_canonical (locals : Nat) (vars : Array (Option UInt64)) (e : Expr) (v : UInt64)
    (valid : e.validate locals = .ok ()) (evaluated : eval vars e = .ok v) : v.toNat < 2^e.width := by
  induction e generalizing v with
  | literal bits n =>
    change Except.ok (mask bits n) = Except.ok v at evaluated
    cases Except.ok.inj evaluated
    exact mask_bound _ _
  | var width slot =>
    change (match vars[slot]? with
      | some (some raw) => Except.ok (mask width raw)
      | _ => Except.error s!"read of undefined local {slot}") = .ok v at evaluated
    split at evaluated <;> try contradiction
    cases Except.ok.inj evaluated
    exact mask_bound _ _
  | unary code arg ih =>
    cases code
    rw [eval] at evaluated
    obtain ⟨w, _, eq⟩ := except_bind_ok evaluated
    change Except.ok (mask arg.width (~~~w)) = .ok v at eq
    cases Except.ok.inj eq
    exact mask_bound _ _
  | cast kind width arg ih =>
    rw [eval] at evaluated
    obtain ⟨w, _, eq⟩ := except_bind_ok evaluated
    change Except.ok (mask width (if kind == .sext then signExtend arg.width w else w)) = .ok v at eq
    cases Except.ok.inj eq
    exact mask_bound _ _
  | binary op lhs rhs leftIH rightIH =>
    rw [Expr.validate] at valid
    obtain ⟨⟨⟩, leftValid, valid⟩ := except_bind_ok valid
    obtain ⟨⟨⟩, rightValid, valid⟩ := except_bind_ok valid
    rw [eval] at evaluated
    obtain ⟨a, left, evaluated⟩ := except_bind_ok evaluated
    obtain ⟨b, right, eq⟩ := except_bind_ok evaluated
    change Except.ok (evalBinary op lhs.width a b) = .ok v at eq
    cases Except.ok.inj eq
    apply binary_bound _ _ _ _ (leftIH _ leftValid left)
    intro nonshift
    simp only [nonshift, Bool.false_or] at valid
    have widths : lhs.width = rhs.width := by
      by_cases equal : lhs.width = rhs.width
      · exact equal
      · simp [equal] at valid
    exact widths ▸ rightIH _ rightValid right
  | select cond yes no condIH yesIH noIH =>
    rw [Expr.validate] at valid
    obtain ⟨⟨⟩, _, valid⟩ := except_bind_ok valid
    obtain ⟨⟨⟩, yesValid, valid⟩ := except_bind_ok valid
    obtain ⟨⟨⟩, noValid, valid⟩ := except_bind_ok valid
    have widths : yes.width = no.width := by
      by_cases equal : yes.width = no.width
      · exact equal
      · simp [equal] at valid
    rw [eval] at evaluated
    obtain ⟨_, _, evaluated⟩ := except_bind_ok evaluated
    split at evaluated
    · exact yesIH _ yesValid evaluated
    · exact widths ▸ noIH _ noValid evaluated

private theorem except_bind_error {α β : Type} {x : Except String α} {f : α → Except String β} {msg : String}
    (h : (x >>= f) = .error msg) : x = .error msg ∨ ∃ v, x = .ok v ∧ f v = .error msg := by
  cases x with
  | ok v => exact .inr ⟨v, rfl, h⟩
  | error err =>
    have same : err = msg := Except.error.inj (show (Except.error err : Except String β) = .error msg from h)
    exact .inl (congrArg Except.error same)

/-- All source expression failures come from a read of an undefined local.
    The select case only recurses into the branch chosen by the condition. -/
theorem veir_source_eval_error (vars : Array (Option UInt64)) (e : Expr) (msg : String)
    (failed : eval vars e = .error msg) :
    ∃ slot : Nat, (∀ v, vars[slot]? ≠ some (some v)) ∧ msg = s!"read of undefined local {slot}" := by
  induction e with
  | literal width value => cases failed
  | var width slot =>
    rw [eval] at failed
    cases look : vars[slot]? with
    | none =>
      rw [look] at failed
      exact ⟨slot, by simp [look], (Except.error.inj (show (Except.error _ : Except String UInt64) = Except.error msg from failed)).symm⟩
    | some inner =>
      cases inner with
      | none =>
        rw [look] at failed
        exact ⟨slot, by simp [look], (Except.error.inj (show (Except.error _ : Except String UInt64) = Except.error msg from failed)).symm⟩
      | some value =>
        rw [look] at failed
        cases failed
  | unary op arg ih =>
    cases op
    rw [eval] at failed
    rcases except_bind_error failed with err | ⟨_, _, impossible⟩
    · exact ih err
    · cases impossible
  | cast kind width arg ih =>
    rw [eval] at failed
    rcases except_bind_error failed with err | ⟨_, _, impossible⟩
    · exact ih err
    · cases impossible
  | binary op lhs rhs leftIH rightIH =>
    rw [eval] at failed
    rcases except_bind_error failed with err | ⟨_, _, failed⟩
    · exact leftIH err
    · rcases except_bind_error failed with err | ⟨_, _, impossible⟩
      · exact rightIH err
      · cases impossible
  | select cond yes no condIH yesIH noIH =>
    rw [eval] at failed
    rcases except_bind_error failed with err | ⟨_, _, failed⟩
    · exact condIH err
    · split at failed
      · exact yesIH failed
      · exact noIH failed

private theorem mapIdxM_go_at {α β : Type} (f : Nat → α → Except String β)
    (xs : List α) (acc : Array β) (out : List β) (h : List.mapIdxM.go f xs acc = .ok out) :
    (∀ i < acc.size, out[i]? = acc[i]?) ∧
    (∀ j x, xs[j]? = some x → ∃ y, f (acc.size + j) x = .ok y ∧ out[acc.size + j]? = some y) := by
  induction xs generalizing acc with
  | nil =>
    have eq : acc.toList = out := Except.ok.inj h
    subst out
    exact ⟨fun _ _ => Array.getElem?_toList, by simp⟩
  | cons x xs ih =>
    rw [List.mapIdxM.go] at h
    obtain ⟨y, hy, rest⟩ := except_bind_ok h
    obtain ⟨keep, later⟩ := ih (acc.push y) rest
    refine ⟨fun i small => ?_, fun j a lookup => ?_⟩
    · rw [keep i (by simp; omega), Array.getElem?_push_lt small, Array.getElem?_eq_getElem small]
    · cases j with
      | zero =>
        cases Option.some.inj lookup
        exact ⟨y, hy, by rw [Nat.add_zero, keep _ (by simp), Array.getElem?_push_size]⟩
      | succ j =>
        rw [List.getElem?_cons_succ] at lookup
        obtain ⟨w, eval, look⟩ := later j a lookup
        rw [Array.size_push] at eval look
        refine ⟨w, ?_⟩
        simpa only [show acc.size + 1 + j = acc.size + (j + 1) by omega] using And.intro eval look

private theorem mapIdxM_at {α β : Type} (f : Nat → α → Except String β) (xs : Array α) (out : Array β)
    (h : xs.mapIdxM f = .ok out) (i : Nat) (x : α) (lookup : xs[i]? = some x) :
    ∃ y, f i x = .ok y ∧ out[i]? = some y := by
  have hList : xs.toList.mapIdxM f = .ok out.toList := by
    rw [← Array.toList_mapIdxM, h]
    rfl
  obtain ⟨y, hy, indexed⟩ := (mapIdxM_go_at f xs.toList #[] out.toList hList).2 i x
    (by simpa only [Array.getElem?_toList] using lookup)
  exact ⟨y, by simpa only [Array.size_empty, Nat.zero_add] using hy, by simpa only [Array.getElem?_toList, Array.size_empty, Nat.zero_add] using indexed⟩

/-- Assembly preserves block order and instructions. Entry constant hoisting
    is the only change to an existing block body. -/
theorem veir_finishModule_block (setup body : VeIR.Output) (m : VeIRModule) (n i : Nat)
    (b : VeIR.DraftBlock) (term : Terminator)
    (finished : VeIR.finishModule setup body n = .ok m)
    (lookup : (setup.blocks ++ body.blocks)[i]? = some b) (terminated : b.term = some term) :
    m.blocks[i]? = some ⟨b.label, b.args, if i == 0 then setup.constantDecls ++ b.body else b.body, term⟩ := by
  unfold VeIR.finishModule at finished
  obtain ⟨source, assembled, rest⟩ := except_bind_ok finished
  obtain ⟨_, _, rest⟩ := except_bind_ok rest
  obtain ⟨_, _, finalized⟩ := except_bind_ok rest
  change Except.ok (⟨source, n⟩ : VeIRModule) = .ok m at finalized
  cases Except.ok.inj finalized
  obtain ⟨result, eval, found⟩ := mapIdxM_at _ _ _ assembled i b lookup
  rw [terminated] at eval
  cases Except.ok.inj eval
  exact found

/-- Every block contributed by the dispatch emitter is retained verbatim
    in the module's block map once assembly succeeds. -/
theorem veir_finishModule_dispatch (setup body : VeIR.Output) (before after : Array VeIR.DraftBlock)
    (n : Nat) (m : VeIRModule) (label : String) (tree : VeIR.Dispatch) (blocks : Blocks)
    (header : 0 < setup.blocks.size)
    (emitted : body.blocks = before ++ tree.draftBlocks label ++ after)
    (finished : VeIR.finishModule setup body n = .ok m) (mapped : buildBlockMap m.blocks = .ok blocks) :
    ∀ b ∈ tree.blocks label, blocks[b.label]? = some b := by
  intro b mem
  obtain ⟨i, bound, atIndex⟩ := List.mem_iff_getElem.mp mem
  let draft := (⟨b.label, b.args, b.body, some b.term⟩ : VeIR.DraftBlock)
  have draftAt : (tree.draftBlocks label)[i]? = some draft := by
    rw [VeIR.Dispatch.draftBlocks, Array.getElem?_map, List.getElem?_toArray,
      List.getElem?_eq_getElem bound, atIndex]
    rfl
  let index := setup.blocks.size + (before.size + i)
  have inPrefix : before.size + i < (before ++ tree.draftBlocks label).size := by
    have count : (tree.draftBlocks label).size = (tree.blocks label).length := by
      simp [VeIR.Dispatch.draftBlocks]
    rw [Array.size_append, count]
    omega
  have inBody : (setup.blocks ++ body.blocks)[index]? = some draft := by
    rw [Array.getElem?_append_right (by dsimp [index]; omega)]
    rw [show index - setup.blocks.size = before.size + i by dsimp [index]; omega, emitted]
    rw [Array.getElem?_append_left inPrefix, Array.getElem?_append_right (by omega)]
    simpa using draftAt
  have exactBlock := veir_finishModule_block setup body m n index draft b.term finished inBody rfl
  have nonzero : index ≠ 0 := by dsimp [index]; omega
  have kept : m.blocks[index]? = some b := by
    cases b
    simpa [nonzero, draft] using exactBlock
  have mem := List.mem_of_getElem? (Array.getElem?_toList.trans kept)
  exact (veir_buildBlockMap_sound _ _ mapped).2.1 b mem

/-- A successfully lowered module has unique labels and SSA definitions. Its
    executable block map resolves each label to precisely the emitted block. -/
theorem veir_finishModule_namespace (setup body : VeIR.Output) (returnCount : Nat) (m : VeIRModule)
    (finished : VeIR.finishModule setup body returnCount = .ok m) :
    ∃ blocks, buildBlockMap m.blocks = .ok blocks ∧
      (m.blocks.toList.map (·.label)).Nodup ∧
      (m.blocks.toList.flatMap VeIRCore.Block.definitions).Nodup ∧
      (∀ b ∈ m.blocks.toList, blocks[b.label]? = some b) := by
  unfold VeIR.finishModule at finished
  obtain ⟨source, _, rest⟩ := except_bind_ok finished
  obtain ⟨blocks, build, rest⟩ := except_bind_ok rest
  obtain ⟨names, checked, finalized⟩ := except_bind_ok rest
  change Except.ok (⟨source, returnCount⟩ : VeIRModule) = .ok m at finalized
  cases Except.ok.inj finalized
  exact ⟨blocks, build, (veir_buildBlockMap_sound _ _ build).1,
    veir_checkDefinitions_sound _ names checked, (veir_buildBlockMap_sound _ _ build).2.1⟩

/-- The exact admission facts checked by the active lowering, including its
    static call graph, encoding limits and the actual assembled module. -/
theorem translate_ok {c : VeIR.Plan.Config} {m : VeIRModule}
    (lowered : VeIR.Plan.translate c = .ok m) :
    c.layout.valid = true ∧ c.size < 2^60 ∧ c.calls.length < 2^55 ∧
    c.p.validate = .ok () ∧ VeIR.Plan.checkSites c = true ∧
    VeIR.Plan.assemble c.size c.output "boot" (VeIR.Plan.graph c) = .ok m := by
  unfold VeIR.Plan.translate at lowered
  by_cases valid : c.layout.valid = true
  · simp only [valid, ite_true] at lowered
    by_cases fits : (decide (c.calls.length < 2^55) && decide (c.size < 2^60)) = true
    · simp only [fits, ite_true] at lowered
      obtain ⟨⟨⟩, checked, rest⟩ := except_bind_ok lowered
      simp only [Bool.and_eq_true, decide_eq_true_eq] at fits
      by_cases sites : VeIR.Plan.checkSites c = true
      · exact ⟨valid, fits.2, fits.1, checked, sites, by simpa only [sites, ite_true] using rest⟩
      · simp only [sites] at rest
        cases rest
    · simp only [fits] at lowered
      cases lowered
  · simp only [valid] at lowered
    cases lowered

/-- The printer and interpreter share the checked SSA and block namespaces. -/
theorem veir_lower_namespace (p : Program) (layout : MemoryLayout) (calls : List Invocation)
    (capacity : Nat) (m : VeIRModule) (lowered : VeIR.lower p layout calls capacity = .ok m) :
    ∃ blocks, buildBlockMap m.blocks = .ok blocks ∧
      (m.blocks.toList.map (·.label)).Nodup ∧
      (m.blocks.toList.flatMap VeIRCore.Block.definitions).Nodup ∧
      (∀ b ∈ m.blocks.toList, blocks[b.label]? = some b) := by
  obtain ⟨_, _, _, _, _, assembled⟩ := translate_ok lowered
  unfold VeIR.Plan.assemble at assembled
  obtain ⟨blocks, build, rest⟩ := except_bind_ok assembled
  obtain ⟨names, checked, finalized⟩ := except_bind_ok rest
  cases Except.ok.inj finalized
  exact ⟨blocks, build, (veir_buildBlockMap_sound _ _ build).1,
    veir_checkDefinitions_sound _ names checked, (veir_buildBlockMap_sound _ _ build).2.1⟩

/-- Returning the same wire is stable under increasing the evaluator's fuel. -/
theorem veir_execFrom_moreFuel (blocks : Blocks) (n fuel extra : Nat) (frame : VeIRCore.Frame)
    (wire : List UInt64) (h : execFrom blocks n fuel frame = .ok wire) :
    execFrom blocks n (fuel + extra) frame = .ok wire := by
  induction fuel generalizing frame with
  | zero => simp [execFrom] at h
  | succ fuel ih =>
    rw [Nat.succ_add, execFrom]
    rw [execFrom] at h
    cases he : step blocks n frame with
    | error error => simp [he, bind, Except.bind] at h
    | ok result =>
      cases result with
      | done w => simpa [he, bind, Except.bind] using h
      | next frame' => exact ih frame' (by simpa [he, bind, Except.bind] using h)

/-- The executed `cond_br` only resolves operands of the selected edge.
    This is the primitive used to keep an unevaluated arm of BNIL select lazy. -/
theorem veir_condBr_selected (blocks : Blocks) (n : Nat) (frame : VeIRCore.Frame)
    (cond : Ref) (yes no : Edge) (bit : UInt64)
    (endOfBody : frame.block.body[frame.index]? = none)
    (term : frame.block.term = .condBr cond yes no)
    (condition : frame.state.integer w1 cond = .ok bit) :
    step blocks n frame =
      (transfer blocks frame.state (if bit != 0 then yes else no)).map Step.next := by
  simp [step, endOfBody, term, condition, bind, Except.bind]
  cases transfer blocks frame.state (if bit != 0 then yes else no) <;> rfl

/-- A finite CFG prefix consisting entirely of successful evaluator steps. -/
inductive Steps (blocks : Blocks) (returns : Nat) : VeIRCore.Frame → Nat → VeIRCore.Frame → Prop
  | refl (frame : VeIRCore.Frame) : Steps blocks returns frame 0 frame
  | next {frame mid last : VeIRCore.Frame} {fuel : Nat}
      (stepOk : step blocks returns frame = .ok (.next mid))
      (rest : Steps blocks returns mid fuel last) : Steps blocks returns frame (fuel + 1) last

theorem Steps.trans {blocks : Blocks} {returns f g : Nat} {first mid last : VeIRCore.Frame}
    (prefixSteps : Steps blocks returns first f mid) (suffixSteps : Steps blocks returns mid g last) :
    Steps blocks returns first (f + g) last := by
  induction prefixSteps with
  | refl => simpa using suffixSteps
  | next one _ ih =>
    rw [Nat.succ_add]
    exact .next one (ih suffixSteps)

theorem Steps.execFrom {blocks : Blocks} {returns fuel rest : Nat} {first last : VeIRCore.Frame}
    (prefixSteps : Steps blocks returns first fuel last) {wire : List UInt64}
    (finish : execFrom blocks returns rest last = .ok wire) :
    execFrom blocks returns (fuel + rest) first = .ok wire := by
  induction prefixSteps with
  | refl => simpa using finish
  | next one more ih =>
    rw [Nat.succ_add, VeIRCore.execFrom]
    simpa [one, bind, Except.bind] using ih finish

/-- Compose a UB-free CFG prefix and its return with the module entry point. -/
theorem veir_exec_of_steps (m : VeIRModule) (blocks : Blocks) (entry : VeIRCore.Block)
    (initial terminal : VeIRCore.Frame) (fuel : Nat) (wire : List UInt64)
    (mapped : buildBlockMap m.blocks = .ok blocks) (first : m.blocks[0]? = some entry)
    (entered : transfer blocks {} ⟨entry.label, []⟩ = .ok initial)
    (steps : Steps blocks m.returnCount initial fuel terminal)
    (finished : step blocks m.returnCount terminal = .ok (.done wire)) :
    exec m (fuel + 1) = .ok wire := by
  have lastStep : execFrom blocks m.returnCount 1 terminal = .ok wire := by
    simp [execFrom, finished, bind, Except.bind]
    rfl
  simp [exec, mapped, first, entered, bind, Except.bind]
  exact steps.execFrom lastStep

private theorem evalOp_preserves_values (s : VeIRCore.State) (op : Op) (v : Value) (next : VeIRCore.State)
    (executed : evalOp s op = .ok (v, next)) : next.values = s.values := by
  cases op <;> simp only [evalOp] at executed
  all_goals repeat' first
    | (obtain ⟨_, _, executed⟩ := except_bind_ok executed)
    | (split at executed <;> try contradiction)
  all_goals cases Except.ok.inj executed; rfl

def instructionDefinitions : Instruction → List String
  | .bind name _ => [name]
  | .store .. => []

/-- A store changes only memory. A binding changes only its named result,
    including when the underlying operation also updates an allocation. -/
theorem veir_execInstruction_frame (s next : VeIRCore.State) (instr : Instruction) (name : String)
    (executed : execInstruction s instr = .ok next) (outside : name ∉ instructionDefinitions instr) :
    next.values[name]? = s.values[name]? := by
  cases instr with
  | bind dst op =>
    rw [execInstruction] at executed
    obtain ⟨⟨v, state⟩, run, result⟩ := except_bind_ok executed
    cases Except.ok.inj result
    simp only [instructionDefinitions, List.mem_singleton] at outside
    rw [Std.HashMap.getElem?_insert, evalOp_preserves_values s op v state run]
    simp [Ne.symm outside]
  | store elem value ptr =>
    rw [execInstruction] at executed
    obtain ⟨_, _, executed⟩ := except_bind_ok executed
    obtain ⟨_, _, executed⟩ := except_bind_ok executed
    obtain ⟨_, _, result⟩ := except_bind_ok executed
    cases Except.ok.inj result
    rfl

private def bindOne (values : Std.HashMap String Value) (binding : Ref × Value) :
    Except String (ForInStep (Std.HashMap String Value)) := do
  let (arg, value) := binding
  unless arg.ty = value.ty do throw "LLVM UB: block argument type mismatch"
  return .yield (values.insert arg.name value)

private theorem bindArguments_frame (bindings : List (Ref × Value)) (values out : Std.HashMap String Value)
    (executed : forIn bindings values (fun pair vals => bindOne vals pair) = .ok out)
    (name : String) (outside : ∀ binding ∈ bindings, binding.1.name ≠ name) :
    out[name]? = values[name]? := by
  induction bindings generalizing values with
  | nil => cases Except.ok.inj executed; rfl
  | cons binding rest ih =>
    rw [List.forIn_cons] at executed
    obtain ⟨result, run, tail⟩ := except_bind_ok executed
    have one := outside binding List.mem_cons_self
    rcases binding with ⟨arg, value⟩
    by_cases typed : arg.ty = value.ty
    · have eq : result = .yield (values.insert arg.name value) := by
        simpa [bindOne, typed, pure, Except.pure, eq_comm] using run
      subst result
      have keep := ih _ tail (fun pair mem => outside pair (List.mem_cons_of_mem _ mem))
      simpa [Std.HashMap.getElem?_insert, one] using keep
    · simp [bindOne, typed, bind, Except.bind] at run

/-- Edge operands are read from the predecessor state. Only the selected
    destination's block arguments can subsequently change SSA lookups. -/
theorem veir_transfer_frame (blocks : Blocks) (s : VeIRCore.State) (edge : Edge) (next : VeIRCore.Frame)
    (entered : transfer blocks s edge = .ok next) (name : String) (outside : name ∉ next.block.args.map (·.name)) :
    next.state.values[name]? = s.values[name]? := by
  unfold transfer at entered
  split at entered <;> try contradiction
  obtain ⟨args, _, tail⟩ := except_bind_ok entered
  split at tail <;> try contradiction
  obtain ⟨values, installed, final⟩ := except_bind_ok tail
  cases Except.ok.inj final
  apply bindArguments_frame _ _ _ installed name
  intro binding mem same
  exact outside (List.mem_map.mpr ⟨binding.1, (List.of_mem_zip mem).1, same⟩)

/-- Names that can be bound by one successful nonterminal step. A block transfer
    can rebind the target's arguments on each traversal of a loop. -/
def stepDefinitions (before after : VeIRCore.Frame) : List String :=
  match before.block.body[before.index]? with
  | some instr => instructionDefinitions instr
  | none => after.block.args.map (·.name)

theorem veir_step_frame (blocks : Blocks) (returns : Nat) (before after : VeIRCore.Frame)
    (executed : step blocks returns before = .ok (.next after)) (name : String)
    (outside : name ∉ stepDefinitions before after) : after.state.values[name]? = before.state.values[name]? := by
  unfold step at executed
  by_cases active : before.block.body[before.index]?.isSome
  · have body := Option.isSome_iff_exists.mp active
    obtain ⟨instr, actual⟩ := body
    simp only [actual] at executed
    obtain ⟨newState, run, result⟩ := except_bind_ok executed
    cases Step.next.inj (Except.ok.inj result)
    exact veir_execInstruction_frame _ _ _ name run (by simpa [stepDefinitions, actual] using outside)
  · have absent : before.block.body[before.index]? = none := by
      cases found : before.block.body[before.index]?
      · rfl
      · simp [found] at active
    simp only [absent] at executed
    have different : name ∉ after.block.args.map (·.name) := by simpa [stepDefinitions, absent] using outside
    cases term : before.block.term with
    | br edge =>
      rw [term] at executed
      obtain ⟨frame, run, result⟩ := except_bind_ok executed
      cases Step.next.inj (Except.ok.inj result)
      exact veir_transfer_frame _ _ _ _ run name different
    | condBr cond yes no =>
      rw [term] at executed
      obtain ⟨_, _, rest⟩ := except_bind_ok executed
      obtain ⟨frame, run, result⟩ := except_bind_ok rest
      cases Step.next.inj (Except.ok.inj result)
      exact veir_transfer_frame _ _ _ _ run name different
    | ret refs =>
      rw [term] at executed
      by_cases arity : refs.length = returns
      · simp only [arity, beq_self_eq_true, ite_true] at executed
        obtain ⟨_, _, result⟩ := except_bind_ok executed
        cases result
      · simp [arity, bind, Except.bind] at executed

/-- A prefix of successful evaluator steps with a declared upper bound on all
    SSA names it can bind. The bound counts edge arguments as well as binds. -/
inductive ScopedSteps (blocks : Blocks) (returns : Nat) (writes : String → Prop) :
    VeIRCore.Frame → Nat → VeIRCore.Frame → Prop
  | refl (frame : VeIRCore.Frame) : ScopedSteps blocks returns writes frame 0 frame
  | next {first mid last : VeIRCore.Frame} {fuel : Nat}
      (stepOk : step blocks returns first = .ok (.next mid))
      (allowed : ∀ name ∈ stepDefinitions first mid, writes name)
      (rest : ScopedSteps blocks returns writes mid fuel last) :
      ScopedSteps blocks returns writes first (fuel + 1) last

theorem ScopedSteps.steps {blocks : Blocks} {returns fuel : Nat} {writes : String → Prop}
    {first last : VeIRCore.Frame} (prefixSteps : ScopedSteps blocks returns writes first fuel last) :
    Steps blocks returns first fuel last := by
  induction prefixSteps with
  | refl => exact .refl _
  | next ok _ _ ih => exact .next ok ih

theorem ScopedSteps.trans {blocks : Blocks} {returns f g : Nat} {writes : String → Prop}
    {first mid last : VeIRCore.Frame} (prefixSteps : ScopedSteps blocks returns writes first f mid)
    (suffixSteps : ScopedSteps blocks returns writes mid g last) :
    ScopedSteps blocks returns writes first (f + g) last := by
  induction prefixSteps with
  | refl => simpa using suffixSteps
  | next ok allowed _ ih =>
    rw [Nat.succ_add]
    exact .next ok allowed (ih suffixSteps)

theorem ScopedSteps.frame {blocks : Blocks} {returns fuel : Nat} {writes : String → Prop}
    {first last : VeIRCore.Frame} (prefixSteps : ScopedSteps blocks returns writes first fuel last)
    (name : String) (outside : ¬writes name) : last.state.values[name]? = first.state.values[name]? := by
  induction prefixSteps with
  | refl => rfl
  | next ok allowed _ ih =>
    exact ih.trans (veir_step_frame _ _ _ _ ok name (fun mem => outside (allowed name mem)))

theorem ScopedSteps.lookup {blocks : Blocks} {returns fuel : Nat} {writes : String → Prop}
    {first last : VeIRCore.Frame} (prefixSteps : ScopedSteps blocks returns writes first fuel last)
    (ref : Ref) (outside : ¬writes ref.name) : last.state.lookup ref = first.state.lookup ref := by
  unfold VeIRCore.State.lookup
  rw [prefixSteps.frame ref.name outside]

/-- Two different blocks in a successfully lowered module cannot define the
    same SSA name. This is a static fact; a loop can execute one definition
    again, so the dynamic footprint must still record that binding. -/
theorem veir_namespace_disjoint (p : Program) (layout : MemoryLayout) (calls : List Invocation)
    (cap : Nat) (m : VeIRModule) (lowered : VeIR.lower p layout calls cap = .ok m)
    (i j : Nat) (left right : VeIRCore.Block) (atLeft : m.blocks[i]? = some left)
    (atRight : m.blocks[j]? = some right) (different : i ≠ j) (name : String)
    (protect : name ∈ left.definitions) : name ∉ right.definitions := by
  obtain ⟨_, _, _, unique, _⟩ := veir_lower_namespace p layout calls cap m lowered
  have pairs := (List.pairwise_flatMap.mp (List.nodup_iff_pairwise_ne.mp unique)).2
  rw [← Array.getElem?_toList] at atLeft atRight
  have bounds {k : Nat} {b : VeIRCore.Block} (h : m.blocks.toList[k]? = some b) : k < m.blocks.toList.length := by
    by_cases valid : k < m.blocks.toList.length
    · exact valid
    · rw [List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt valid)] at h
      cases h
  have li := bounds atLeft
  have rj := bounds atRight
  rw [List.getElem?_eq_getElem li] at atLeft
  rw [List.getElem?_eq_getElem rj] at atRight
  have eql := Option.some.inj atLeft
  have eqr := Option.some.inj atRight
  intro redefined
  rcases Nat.lt_or_gt_of_ne different with lt | gt
  · have pair := List.pairwise_iff_getElem.mp pairs i j li rj lt
    rw [eql, eqr] at pair
    exact pair name protect name redefined rfl
  · have pair := List.pairwise_iff_getElem.mp pairs j i rj li gt
    rw [eqr, eql] at pair
    exact pair name redefined name protect rfl

/-- A prefix scoped to one lowered block preserves every lookup of names
    defined in a distinct block. Phis that bind other blocks' arguments must
    be counted in the scope if they execute during the prefix. -/
theorem veir_scoped_block_lookup (p : Program) (layout : MemoryLayout) (calls : List Invocation)
    (cap : Nat) (m : VeIRModule) (lowered : VeIR.lower p layout calls cap = .ok m)
    (i j : Nat) (left right : VeIRCore.Block) (atLeft : m.blocks[i]? = some left)
    (atRight : m.blocks[j]? = some right) (different : i ≠ j)
    (blocks : Blocks) (fuel : Nat) (before after : VeIRCore.Frame)
    (prefixSteps : ScopedSteps blocks m.returnCount (· ∈ right.definitions) before fuel after)
    (ref : Ref) (protect : ref.name ∈ left.definitions) : after.state.lookup ref = before.state.lookup ref :=
  prefixSteps.lookup ref (veir_namespace_disjoint p layout calls cap m lowered i j left right atLeft atRight different
    ref.name protect)

private theorem step_at_instruction {blocks : Blocks} {returns : Nat} {frame : VeIRCore.Frame}
    {instr : Instruction} {state : VeIRCore.State} (look : frame.block.body[frame.index]? = some instr)
    (executes : execInstruction frame.state instr = .ok state) :
    step blocks returns frame = .ok (.next {frame with index := frame.index + 1, state}) := by
  simp [step, look, executes, bind, Except.bind]
  rfl

private theorem step_br_empty {blocks : Blocks} {returns : Nat} {frame : VeIRCore.Frame}
    {target : String} {block : VeIRCore.Block} (endBody : frame.block.body[frame.index]? = none)
    (term : frame.block.term = .br ⟨target, []⟩) (defined : blocks[target]? = some block)
    (args : block.args = []) : step blocks returns frame = .ok (.next ⟨block, 0, frame.state⟩) := by
  simp [step, endBody, term, transfer, defined, args, bind, Except.bind]
  rfl

private theorem transfer_empty (blocks : Blocks) (s : VeIRCore.State)
    (label : String) (b : VeIRCore.Block) (defined : blocks[label]? = some b) (args : b.args = []) :
    transfer blocks s ⟨label, []⟩ = .ok ⟨b, 0, s⟩ := by
  simp [transfer, defined, args, bind, Except.bind]
  rfl

private def assignSSA (s : VeIRCore.State) (name : String) (value : Value) : VeIRCore.State :=
  {s with values := s.values.insert name value}

private theorem integer_assigned (s : VeIRCore.State) (r : Ref) (w : Width) (v : UInt64)
    (typed : r.ty = .int w) : (assignSSA s r.name (.int w v)).integer w r = .ok v := by
  simp [assignSSA, VeIRCore.State.integer, VeIRCore.State.lookup, typed,
    Value.ty, bind, Except.bind, pure, Except.pure]

private theorem integer_unaffected (s : VeIRCore.State) (name : String) (value : Value)
    (r : Ref) (w : Width) (distinct : name ≠ r.name) :
    (assignSSA s name value).integer w r = s.integer w r := by
  unfold VeIRCore.State.integer VeIRCore.State.lookup
  simp [assignSSA, Std.HashMap.getElem?_insert, distinct]

/-- Execute the three operations used by the initialization guard. Backing
    flags are defined cells even when the corresponding data is unwritten.
    The false continuation can therefore be reached through a successful
    LLVM execution of the check. -/
theorem veir_initialized_prefix (blocks : Blocks) (returns : Nat) (frame : VeIRCore.Frame)
    (ptr one flag test : Ref) (buffer : Buffer) (idx : Nat) (alloc : Allocation) (value : UInt64)
    (ready trap : String) (target : VeIRCore.Block)
    (flagTyped : flag.ty = .int w8) (testTyped : test.ty = .int w1)
    (distinct : flag.name ≠ one.name) (oneValue : frame.state.integer w8 one = .ok 1)
    (pointer : frame.state.pointer ptr = .ok ⟨buffer, (idx : Int)⟩)
    (allocated : frame.state.memory[buffer]? = some alloc) (elem : alloc.elem = .i8) (bound : idx < alloc.size)
    (cell : backingCell frame.state buffer idx = some value)
    (loadFlag : frame.block.body[frame.index]? = some (.bind flag.name (.load .i8 ptr)))
    (testFlag : frame.block.body[frame.index + 1]? = some (.bind test.name (.icmp .eq w8 flag one)))
    (endOfBody : frame.block.body[frame.index + 2]? = none)
    (branch : frame.block.term = .condBr test ⟨ready, []⟩ ⟨trap, []⟩)
    (destination : blocks[if value = 1 then ready else trap]? = some target) (noArgs : target.args = []) :
    ∃ after, Steps blocks returns frame 3 ⟨target, 0, after⟩ ∧ after.memory = frame.state.memory := by
  let loaded := assignSSA frame.state flag.name (.int w8 value)
  let good := truth (evalPred .eq w8 value 1)
  let tested := assignSSA loaded test.name (.int w1 good)
  let afterLoad := {frame with index := frame.index + 1, state := loaded}
  let afterCompare := {frame with index := frame.index + 2, state := tested}
  have evaluation := veir_load_backingCell frame.state ptr .i8 buffer idx alloc pointer allocated elem bound
  rw [cell] at evaluation
  have loadedStep : step blocks returns frame = .ok (.next afterLoad) := by
    apply step_at_instruction loadFlag
    simp [execInstruction, evaluation, loaded, assignSSA, Element.width, bind, Except.bind, pure, Except.pure]
  have readFlag : loaded.integer w8 flag = .ok value := integer_assigned _ _ _ _ flagTyped
  have readOne : loaded.integer w8 one = .ok 1 :=
    (integer_unaffected _ _ _ _ _ distinct).trans oneValue
  have testStep : step blocks returns afterLoad = .ok (.next afterCompare) := by
    apply step_at_instruction testFlag
    change execInstruction loaded (.bind test.name (.icmp .eq w8 flag one)) = .ok tested
    simp [execInstruction, evalOp, readFlag, readOne, tested, assignSSA, good, bind, Except.bind, pure, Except.pure]
  have readTest : tested.integer w1 test = .ok good := integer_assigned _ _ _ _ testTyped
  have branchStep := veir_condBr_selected blocks returns afterCompare test ⟨ready, []⟩ ⟨trap, []⟩ good
    endOfBody branch readTest
  have selected : (if (good != 0) = true then (⟨ready, []⟩ : Edge) else ⟨trap, []⟩) =
      ⟨if value = 1 then ready else trap, []⟩ := by
    by_cases h : value = 1 <;> simp [good, evalPred, truth, h]
  change _ = Except.map Step.next (transfer blocks tested _) at branchStep
  rw [selected, transfer_empty blocks tested _ _ destination noArgs] at branchStep
  exact ⟨tested, .next loadedStep (.next testStep (.next branchStep (.refl _))), rfl⟩

private theorem dispatch_pivot_not_resume (label : String) :
    (VeIR.Dispatch.pivotRef label).name ≠ "%resume" := by
  intro equal
  have h := congrArg (fun name : String => name.toList[2]?) equal
  simp [VeIR.Dispatch.pivotRef, VeIR.intRef, String.toList_append] at h

private theorem dispatch_test_not_resume (label : String) :
    (VeIR.Dispatch.testRef label).name ≠ "%resume" := by
  intro equal
  have h := congrArg (fun name : String => name.toList[2]?) equal
  simp [VeIR.Dispatch.testRef, VeIR.intRef, String.toList_append] at h

/-- Execute the exact continuation blocks used by `emitDispatch`. With the
    emitted blocks and destination in the block map, the selected continuation
    is reached without changing memory or evaluating the untaken CFG edge. -/
theorem veir_dispatch_steps (blocks : Blocks) (returns : Nat) (tree : VeIR.Dispatch)
    (label : String) (s : VeIRCore.State) (key : UInt64) (dest : VeIRCore.Block)
    (present : ∀ b ∈ tree.blocks label, blocks[b.label]? = some b)
    (resume : s.integer w64 (VeIR.intRef "%resume") = .ok key)
    (destination : blocks[tree.route key]? = some dest) (destArgs : dest.args = []) :
    ∃ fuel after, Steps blocks returns ⟨tree.entryBlock label, 0, s⟩ fuel ⟨dest, 0, after⟩ ∧
      after.memory = s.memory := by
  induction tree generalizing label s with
  | leaf target =>
    exact ⟨1, s, .next (step_br_empty rfl rfl destination destArgs) (.refl _), rfl⟩
  | split pivot left right ihLeft ihRight =>
    let pivotRef := VeIR.Dispatch.pivotRef label
    let testRef := VeIR.Dispatch.testRef label
    let condition := evalPred .ult w64 key pivot.toUInt64
    let afterConst := assignSSA s pivotRef.name (.int w64 pivot.toUInt64)
    let afterTest := assignSSA afterConst testRef.name (.int w1 (truth condition))
    let entry := (VeIR.Dispatch.split pivot left right).entryBlock label
    have firstStep : step blocks returns ⟨entry, 0, s⟩ = .ok (.next ⟨entry, 1, afterConst⟩) := by
      apply step_at_instruction rfl
      have canonical := mask_small w64 pivot.toUInt64 (UInt64.toNat_lt _)
      change execInstruction s (.bind pivotRef.name (.const w64 pivot.toUInt64)) = .ok afterConst
      simp [execInstruction, evalOp, afterConst, assignSSA, canonical, bind, Except.bind, pure, Except.pure]
    have resumeAfterConst : afterConst.integer w64 (VeIR.intRef "%resume") = .ok key :=
      (integer_unaffected s _ _ _ _ (dispatch_pivot_not_resume label)).trans resume
    have readPivot : afterConst.integer w64 pivotRef = .ok pivot.toUInt64 :=
      integer_assigned s pivotRef w64 pivot.toUInt64 rfl
    have secondStep : step blocks returns ⟨entry, 1, afterConst⟩ = .ok (.next ⟨entry, 2, afterTest⟩) := by
      apply step_at_instruction rfl
      change execInstruction afterConst (.bind testRef.name (.icmp .ult w64 (VeIR.intRef "%resume") pivotRef)) =
        .ok afterTest
      simp [execInstruction, evalOp, resumeAfterConst, readPivot, bind, Except.bind, afterTest,
        assignSSA, condition, pure, Except.pure]
    have readTest : afterTest.integer w1 testRef = .ok (truth condition) :=
      integer_assigned afterConst testRef w1 (truth condition) rfl
    have resumeAfterTest : afterTest.integer w64 (VeIR.intRef "%resume") = .ok key :=
      (integer_unaffected afterConst _ _ _ _ (dispatch_test_not_resume label)).trans resumeAfterConst
    have branchStep := veir_condBr_selected blocks returns ⟨entry, 2, afterTest⟩ testRef
      ⟨VeIR.Dispatch.leftLabel label, []⟩ ⟨VeIR.Dispatch.rightLabel label, []⟩ _ rfl rfl readTest
    have presentLeft : ∀ b ∈ left.blocks (VeIR.Dispatch.leftLabel label), blocks[b.label]? = some b := by
      intro b mem
      apply present
      simp [VeIR.Dispatch.blocks, mem]
    have presentRight : ∀ b ∈ right.blocks (VeIR.Dispatch.rightLabel label), blocks[b.label]? = some b := by
      intro b mem
      apply present
      simp [VeIR.Dispatch.blocks, mem]
    cases decision : condition with
    | false =>
      let rightLabel := VeIR.Dispatch.rightLabel label
      have rightFound : blocks[rightLabel]? = some (right.entryBlock rightLabel) := by
        have labelEq : (right.entryBlock rightLabel).label = rightLabel := by cases right <;> rfl
        have found := presentRight (right.entryBlock rightLabel) (by rw [VeIR.Dispatch.blocks.eq_def]; exact List.mem_cons_self)
        simpa only [labelEq] using found
      have noArgs : (right.entryBlock rightLabel).args = [] := by cases right <;> rfl
      simp [decision, truth] at branchStep
      change _ = (transfer blocks afterTest ⟨rightLabel, []⟩).map Step.next at branchStep
      rw [transfer_empty _ _ _ _ rightFound noArgs] at branchStep
      have destRight : blocks[right.route key]? = some dest := by
        have outcome : evalPred .ult w64 key pivot.toUInt64 = false := decision
        simpa [VeIR.Dispatch.route, outcome] using destination
      obtain ⟨fuel, after, shorter, mem⟩ := ihRight rightLabel afterTest presentRight resumeAfterTest destRight
      exact ⟨fuel + 3, after, .next firstStep (.next secondStep (.next branchStep shorter)), mem⟩
    | true =>
      let leftLabel := VeIR.Dispatch.leftLabel label
      have leftFound : blocks[leftLabel]? = some (left.entryBlock leftLabel) := by
        have labelEq : (left.entryBlock leftLabel).label = leftLabel := by cases left <;> rfl
        have found := presentLeft (left.entryBlock leftLabel) (by rw [VeIR.Dispatch.blocks.eq_def]; exact List.mem_cons_self)
        simpa only [labelEq] using found
      have noArgs : (left.entryBlock leftLabel).args = [] := by cases left <;> rfl
      simp [decision, truth] at branchStep
      change _ = (transfer blocks afterTest ⟨leftLabel, []⟩).map Step.next at branchStep
      rw [transfer_empty _ _ _ _ leftFound noArgs] at branchStep
      have destLeft : blocks[left.route key]? = some dest := by
        have outcome : evalPred .ult w64 key pivot.toUInt64 = true := decision
        simpa [VeIR.Dispatch.route, outcome] using destination
      obtain ⟨fuel, after, shorter, mem⟩ := ihLeft leftLabel afterTest presentLeft resumeAfterTest destLeft
      exact ⟨fuel + 3, after, .next firstStep (.next secondStep (.next branchStep shorter)), mem⟩

/-- A valid resume index reaches its block using the actual emitted LLVM
    comparisons and branches. -/
theorem veir_dispatch_resume (blocks : Blocks) (returns : Nat) (resumes : Array String)
    (label : String) (s : VeIRCore.State) (key : UInt64) (target : String) (dest : VeIRCore.Block)
    (limit : resumes.size < 2^64)
    (present : ∀ b ∈ (VeIR.Dispatch.build resumes 0 resumes.size).blocks label, blocks[b.label]? = some b)
    (resume : s.integer w64 (VeIR.intRef "%resume") = .ok key)
    (index : resumes[key.toNat]? = some target)
    (found : blocks[target]? = some dest) (args : dest.args = []) :
    ∃ fuel after, Steps blocks returns
      ⟨(VeIR.Dispatch.build resumes 0 resumes.size).entryBlock label, 0, s⟩ fuel ⟨dest, 0, after⟩ ∧
       after.memory = s.memory := by
  have valid : key.toNat < resumes.size := by
    by_cases inside : key.toNat < resumes.size
    · exact inside
    · rw [Array.getElem?_eq_none (by omega)] at index
      contradiction
  have chosen := veir_dispatchTree_sound resumes 0 resumes.size key (Nat.zero_le _) valid (Nat.le_refl _) limit
  rw [index] at chosen
  exact veir_dispatch_steps blocks returns _ label s key dest present resume (by rw [chosen]; exact found) args

/-- The continuation emitter appends precisely the blocks used in the
    execution theorem. Neither allocation counter advances. -/
theorem veir_emitDispatch_blocks (s : VeIR.Output) (label : String) (tree : VeIR.Dispatch) :
    let blocks := s.blocks ++ tree.draftBlocks label
    (VeIR.emitDispatch label tree).run s =
      .ok ((), {s with blocks, point := blocks.size - 1, localValues := {}}) := by
  rfl

/-- An absent definition produces an error before the operation can proceed. -/
theorem llvm_undefined_ssa (s : VeIRCore.State) (r : Ref) (h : s.values[r.name]? = none) :
    s.lookup r = .error s!"LLVM UB: undefined SSA name {r.name}" := by
  simp [VeIRCore.State.lookup, h] <;> rfl

theorem llvm_undefined_block (blocks : Blocks) (s : VeIRCore.State) (dest : Edge)
    (h : blocks[dest.target]? = none) :
    transfer blocks s dest = .error s!"LLVM UB: undefined block {dest.target}" := by
  simp [transfer, h] <;> rfl

theorem llvm_allocation_oob (s : VeIRCore.State) (p : Pointer) (elem : Element) (a : Allocation)
    (allocated : allocation s p elem = .ok a)
    (outside : p.offset < 0 ∨ a.size ≤ p.offset.toNat) :
    checkedAccess s p elem = .error "LLVM UB: out-of-bounds allocation access" := by
  rcases outside with neg | endOfAlloc
  · simp [checkedAccess, allocated, bind, Except.bind, Int.not_le_of_gt neg] <;> rfl
  · simp [checkedAccess, allocated, bind, Except.bind, Nat.not_lt_of_le endOfAlloc] <;> rfl

theorem llvm_uninitialized_load (s : VeIRCore.State) (r : Ref) (elem : Element)
    (p : Pointer) (a : Allocation) (pointer : s.pointer r = .ok p)
    (inside : checkedAccess s p elem = .ok a) (unwritten : a.cells[p.offset.toNat]? = none) :
    evalOp s (.load elem r) = .error "LLVM UB: uninitialized allocation element" := by
  simp [evalOp, pointer, inside, unwritten, bind, Except.bind] <;> rfl

/-- A cache hit reuses the existing SSA reference without emitting a load. -/
theorem veir_readLocal_cacheHit (s : VeIR.Output) (slot : Nat) (r : Ref)
    (hit : s.localValues[slot]? = some r) :
    (VeIR.readLocal slot).run s = .ok (r, s) := by
  unfold VeIR.readLocal
  rw [StateT.run_bind, StateT.run_get]
  simp [hit]
  rfl

/-- The builder starts a block with no cached SSA references. -/
theorem veir_begin_clears_cache (s : VeIR.Output) (label : String) (args : List Ref) :
    ((VeIR.begin label args).run s).map (fun (_, out) => out.localValues) = .ok {} := by
  rfl

theorem veir_reserveLocals (s : VeIR.Output) (size : Nat) :
    (VeIR.reserveLocals size).run s = .ok (s.nextSlot, {s with nextSlot := s.nextSlot + size}) := by
  rfl

theorem veir_fresh (s : VeIR.Output) (tag : String) :
    (VeIR.fresh tag).run s = .ok (s!"{tag}{s.nextName}", {s with nextName := s.nextName + 1}) := by
  rfl

/-- A cache hit that is already at the word width needs no target steps. The
    cached SSA value must agree with the source slot in the current frame. -/
theorem veir_cached_word (s : VeIR.Output) (target : VeIRCore.State) (locals : Array (Option UInt64))
    (base slot : Nat) (ref : Ref) (value : UInt64)
    (cached : s.localValues[base + slot]? = some ref)
    (related : target.integer w64 ref = .ok value)
    (source : locals[slot]? = some (some value)) :
    (VeIR.expression base (.var 64 slot)).run s = .ok (ref, s) ∧
    (target.integer w64 ref = eval locals (.var 64 slot)) := by
  constructor
  · rw [VeIR.expression, StateT.run_bind, veir_readLocal_cacheHit _ _ _ cached]
    rfl
  · have canonical := mask_small w64 value (UInt64.toNat_lt value)
    change mask 64 value = value at canonical
    rw [eval, source]
    change target.integer w64 ref = Except.ok (mask 64 value)
    rw [canonical]
    exact related

/-- Emitting an instruction binds one fresh SSA name at the active block. -/
theorem veir_inst (s : VeIR.Output) (op : Op) :
    let name := s!"%v{s.nextName}"
    (VeIR.inst op).run s = .ok (⟨name, op.resultType⟩, {s with
      nextName := s.nextName + 1
      blocks := s.blocks.modify s.point fun b => {b with body := b.body.push (.bind name op)}}) := by
  rfl

/-- For a narrow cached read, the emitted truncation produces precisely the
    source's masked slot value. The associated builder adds exactly that
    binding and leaves the cache and allocated slots intact. -/
theorem veir_cached_narrow (s : VeIR.Output) (target : VeIRCore.State) (locals : Array (Option UInt64))
    (base slot : Nat) (w : Width) (ref : Ref) (value : UInt64) (small : w.bits < 64)
    (cached : s.localValues[base + slot]? = some ref)
    (related : target.integer w64 ref = .ok value)
    (source : locals[slot]? = some (some value)) :
    let name := s!"%v{s.nextName}"
    let op := Op.trunc w64 w ref
    (VeIR.expression base (.var w.bits slot)).run s = (VeIR.inst op).run s ∧
    (match eval locals (.var w.bits slot) with
      | .ok emitted => execInstruction target (.bind name op) =
          .ok {target with values := target.values.insert name (.int w emitted)}
      | .error _ => False) := by
  constructor
  · rw [VeIR.expression, StateT.run_bind, veir_readLocal_cacheHit _ _ _ cached]
    have checked : Width.checked w.bits = .ok w := by
      cases w with
      | mk bits pos le => simp [Width.checked, pos, le]
    have other : ¬64 = w.bits := by omega
    have checked64 : Width.checked 64 = .ok w64 := rfl
    simp only [VeIR.convert, other, Bool.false_eq_true, beq_iff_eq, checked64, checked, small, ite_false, ite_true]
    rfl
  · have larger : w.bits < w64.bits := small
    simp [eval, source, execInstruction, evalOp, related, larger, bind, Except.bind, pure, Except.pure]

private theorem veir_constant_blocks (s t : VeIR.Output) (n : UInt64) (w : Nat) (r : Ref)
    (h : (VeIR.constant n w).run s = .ok (r, t)) : t.blocks = s.blocks ∧ t.point = s.point := by
  unfold VeIR.constant at h
  rw [StateT.run_bind, StateT.run_get] at h
  simp only [pure, Except.pure, bind, Except.bind] at h
  cases hit : s.constants[(w, n)]? with
  | some _ =>
    rw [hit] at h
    cases Except.ok.inj h
    exact ⟨rfl, rfl⟩
  | none =>
    rw [hit] at h
    cases checked : Width.checked w with
    | error _ => rw [checked] at h; cases h
    | ok _ =>
      rw [checked] at h
      cases Except.ok.inj h
      exact ⟨rfl, rfl⟩

private theorem veir_instance_current_block (s t : VeIR.Output) (op : Op) (r : Ref)
    (before : VeIR.DraftBlock) (openBlock : s.blocks[s.point]? = some before)
    (run : (VeIR.inst op).run s = .ok (r, t)) :
    t.point = s.point ∧ r.ty = op.resultType ∧
    t.blocks[t.point]? = some {before with body := before.body.push (.bind r.name op)} := by
  rw [veir_inst] at run
  cases Except.ok.inj run
  refine ⟨rfl, rfl, ?_⟩
  simp [Array.getElem?_modify, openBlock]

/-- The initialization builder emits exactly a flag load, its test, and the
    branch to a fresh empty continuation or the shared trap block. -/
theorem veir_initialized_emitted (s t : VeIR.Output) (ptr : Ref) (before : VeIR.DraftBlock)
    (current : s.blocks[s.point]? = some before)
    (built : (VeIR.requireInitialized ptr).run s = .ok ((), t)) :
    ∃ (flag one test : Ref) (label : String),
      flag.ty = .int w8 ∧ test.ty = .int w1 ∧ t.point ≠ s.point ∧
      t.blocks[s.point]? = some {before with
        body := before.body.push (.bind flag.name (.load .i8 ptr)) |>.push (.bind test.name (.icmp .eq w8 flag one))
        term := some (.condBr test ⟨label, []⟩ ⟨"trap", []⟩)} ∧
      t.blocks[t.point]? = some ⟨label, [], #[], none⟩ := by
  unfold VeIR.requireInitialized VeIR.load at built
  simp only [StateT.run_bind] at built
  obtain ⟨⟨flag, loaded⟩, loadRun, rest⟩ := except_bind_ok built
  obtain ⟨⟨one, withOne⟩, oneRun, rest⟩ := except_bind_ok rest
  have cmp : VeIR.cmp .eq flag one 8 = VeIR.inst (.icmp .eq w8 flag one) := rfl
  rw [cmp] at rest
  obtain ⟨⟨test, tested⟩, testRun, rest⟩ := except_bind_ok rest
  obtain ⟨⟨label, named⟩, nameRun, rest⟩ := except_bind_ok rest
  obtain ⟨⟨_, terminated⟩, closeRun, opened⟩ := except_bind_ok rest
  obtain ⟨lp, flagType, loadBody⟩ := veir_instance_current_block _ _ _ _ _ current loadRun
  obtain ⟨ob, op⟩ := veir_constant_blocks _ _ _ _ _ oneRun
  have loadInPlace : withOne.blocks[withOne.point]? =
      some {before with body := before.body.push (.bind flag.name (.load .i8 ptr))} := by
    rwa [ob, op]
  obtain ⟨tp, testType, testBody⟩ := veir_instance_current_block _ _ _ _ _ loadInPlace testRun
  rw [veir_fresh] at nameRun
  cases Except.ok.inj nameRun
  cases Except.ok.inj closeRun
  cases Except.ok.inj opened
  have bound : tested.point < tested.blocks.size := by
    by_cases h : tested.point < tested.blocks.size
    · exact h
    · rw [Array.getElem?_eq_none (Nat.le_of_not_gt h)] at testBody
      cases testBody
  have samePoint : tested.point = s.point := tp.trans (op.trans lp)
  refine ⟨flag, one, test, s!"initialized{tested.nextName}", flagType, testType, ?_, ?_, ?_⟩
  · change (tested.blocks.modify _ _).size ≠ s.point
    rw [Array.size_modify, ← samePoint]
    omega
  · rw [← samePoint]
    change ((tested.blocks.modify tested.point _).push _)[tested.point]? = _
    rw [Array.getElem?_push_lt (by simpa using bound), ← Array.getElem?_eq_getElem (by simpa using bound)]
    simp [Array.getElem?_modify, testBody]
  · exact Array.getElem?_push_size

/-- Runtime values for hoisted constants after the entry code has executed. -/
def ConstantsLive (out : VeIR.Output) (state : VeIRCore.State) : Prop :=
  ∀ (name : String) (w : Width) (word : UInt64),
    Instruction.bind name (.const w word) ∈ out.constantDecls.toList →
    state.integer w ⟨name, .int w⟩ = .ok (mask w.bits word)

/-- Literal lowering contributes no runtime expression instructions. It
    produces a reference to the appropriately masked entry constant. -/
theorem veir_expression_literal_sound (s t : VeIR.Output) (target : VeIRCore.State)
    (vars : Array (Option UInt64)) (base bits : Nat) (value : UInt64) (ref : Ref)
    (pool : ConstantsDeclared s) (live : ConstantsLive t target)
    (lowered : (VeIR.expression base (.literal bits value)).run s = .ok (ref, t)) :
    t.blocks = s.blocks ∧ t.point = s.point ∧
      ∃ w : Width, w.bits = bits ∧ ref.ty = .int w ∧ target.integer w ref = eval vars (.literal bits value) := by
  change (VeIR.constant (mask bits value) bits).run s = .ok (ref, t) at lowered
  have unchanged := veir_constant_blocks _ _ _ _ _ lowered
  obtain ⟨pool', indexed⟩ := veir_constant_declared _ _ _ _ _ pool lowered
  obtain ⟨w, width, typed, bindRef⟩ := pool' _ _ _ indexed
  refine ⟨unchanged.1, unchanged.2, w, width, typed, ?_⟩
  have word := live _ _ _ bindRef
  cases ref with
  | mk name typ =>
    change typ = .int w at typed
    subst typ
    rw [width] at word
    have idempotent : mask bits (mask bits value) = mask bits value := by
      rw [← width]
      exact mask_small w _ (mask_bound _ _)
    simpa only [eval, pure, Except.pure, idempotent] using word

theorem veir_disjoint_slots (base count caller callee : Nat) (h : caller < count) :
    base + caller < (base + count) + callee := by omega

end Silmaril.Proofs.Machine.BNIL.VeIRSound
