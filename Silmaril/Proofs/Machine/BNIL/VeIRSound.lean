module

public import Silmaril.Machine.BNIL.VeIR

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

theorem veir_disjoint_slots (base count caller callee : Nat) (h : caller < count) :
    base + caller < (base + count) + callee := by omega

end Silmaril.Proofs.Machine.BNIL.VeIRSound
