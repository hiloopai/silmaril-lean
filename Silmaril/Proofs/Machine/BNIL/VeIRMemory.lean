module

public import Silmaril.Proofs.Machine.BNIL.VeIRWords

public section

namespace Silmaril.Proofs.Machine.BNIL.VeIRSound

open Silmaril.Machine.BNIL VeIRCore

local instance : LawfulBEq Buffer where
  eq_of_beq := by
    intro a b h
    cases a <;> cases b <;> simp_all [BEq.beq, instBEqBuffer.beq]
  rfl := by
    intro a
    cases a <;> simp [BEq.beq, instBEqBuffer.beq]

/-- A concrete backing cell. Both initialized and unwritten cells retain
    their allocation identity and element type. -/
def backingCell (s : VeIRCore.State) (buffer : Buffer) (index : Nat) : Option UInt64 :=
  s.memory[buffer]?.bind fun alloc => alloc.cells[index]?

/-- For an allocation-backed pointer with an in-bounds element index, a load
    returns the cell's exact value when initialized and otherwise reports UB. -/
theorem veir_load_backingCell (s : VeIRCore.State) (ref : Ref) (elem : Element)
    (buffer : Buffer) (index : Nat) (alloc : Allocation)
    (ptr : s.pointer ref = .ok ⟨buffer, (index : Int)⟩)
    (mem : s.memory[buffer]? = some alloc) (ty : alloc.elem = elem) (bound : index < alloc.size) :
    evalOp s (.load elem ref) =
      match backingCell s buffer index with
      | some value => .ok (.int elem.width value, s)
      | none => .error "LLVM UB: uninitialized allocation element" := by
  have access : checkedAccess s ⟨buffer, (index : Int)⟩ elem = .ok alloc := by
    simp [checkedAccess, allocation, mem, ty, bound, bind, Except.bind, pure, Except.pure]
  simp [evalOp, ptr, access, backingCell, mem, bind, Except.bind, pure, Except.pure]
  cases alloc.cells[index]? <;> rfl

/-- A successful store to a defined cell updates precisely that cell and
    leaves all SSA bindings intact. This also covers writes that initialize
    an unwritten cell. -/
theorem veir_store_backingCell (s : VeIRCore.State) (ref value : Ref) (elem : Element)
    (buffer : Buffer) (index : Nat) (alloc : Allocation) (word : UInt64)
    (read : s.integer elem.width value = .ok word)
    (ptr : s.pointer ref = .ok ⟨buffer, (index : Int)⟩)
    (mem : s.memory[buffer]? = some alloc) (ty : alloc.elem = elem) (bound : index < alloc.size) :
    ∃ next, execInstruction s (.store elem value ref) = .ok next ∧ next.values = s.values ∧
      ∀ b i, backingCell next b i = if b = buffer ∧ i = index then some word else backingCell s b i := by
  refine ⟨{s with memory := s.memory.insert buffer {alloc with cells := alloc.cells.insert index word}}, ?_, rfl, ?_⟩
  · simp [execInstruction, read, ptr, checkedAccess, allocation, mem, ty, bound, bind, Except.bind, pure, Except.pure]
  · intro b i
    by_cases sameBuffer : b = buffer
    · subst b
      by_cases sameIndex : i = index
      · subst i
        simp [backingCell]
      · simp [backingCell, mem, sameIndex, Ne.symm sameIndex, Std.HashMap.getElem?_insert]
    · simp [backingCell, sameBuffer, Ne.symm sameBuffer, Std.HashMap.getElem?_insert]

private theorem signed_index (word : UInt64) (fits : word.toNat < 2^63) : word.toInt64.toInt = (word.toNat : Int) := by
  have eq : (UInt64.ofNat word.toNat).toInt64 = Int64.ofNat word.toNat := rfl
  rw [UInt64.ofNat_toNat] at eq
  exact eq ▸ Int64.toInt_ofNat_of_lt fits

/-- Dynamic GEP preserves the allocation tag and adds the nonnegative i64
    index used by the emitter. Range validation for the subsequent access
    remains a separate obligation. -/
theorem veir_gep_backingCell (s : VeIRCore.State) (elem : Element) (ptr idx : Ref)
    (buffer : Buffer) (base : Nat) (index : UInt64) (alloc : Allocation)
    (resolved : s.pointer ptr = .ok ⟨buffer, (base : Int)⟩)
    (read : s.integer w64 idx = .ok index) (fits : index.toNat < 2^63)
    (backed : s.memory[buffer]? = some alloc) (kind : alloc.elem = elem) :
    evalOp s (.gepDyn elem ptr idx) = .ok (.ptr ⟨buffer, (base + index.toNat : Nat)⟩, s) := by
  simp [evalOp, resolved, read, signed_index index fits, allocation, backed, kind,
    bind, Except.bind, pure, Except.pure]

/-- The three unsigned i64 comparisons in the region dispatch code accept
    exactly the accesses contained in the region. -/
theorem veir_regionDispatch_iff_contains (r : MemRegion) (addr : UInt64) (width : Nat)
    (sizeBound : r.size < 2^64) (widthBound : width < 2^64) :
    (evalPred .uge w64 addr r.base &&
      (evalPred .ule w64 width.toUInt64 r.size.toUInt64 &&
        evalPred .ule w64 (addr - r.base) (r.size.toUInt64 - width.toUInt64))) =
      r.contains addr width := by
  have widthNat := veir_toNat_of_lt widthBound
  have sizeNat := veir_toNat_of_lt sizeBound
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
  rw [UInt64.toNat_add, veir_toNat_of_lt hbefore, Nat.mod_eq_of_lt hoff]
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
  simp [evalBin, BinOp.isShift, byteAt, w64, veir_toNat_of_lt h64, Nat.not_le_of_lt bound, Except.map]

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
  have all (v : UInt64) : mask 64 v = v := veir_mask_small w64 v (UInt64.toNat_lt v)
  simp [evalBin, BinOp.isShift, veir_toNat_of_lt h64, w64, Nat.not_le_of_lt bound, all, bind, Except.bind]

/-- The source load loop from a given byte index and accumulated word. The
    width stays fixed so both endiannesses use the original access width. -/
@[expose] def sourceLoadFrom (memory : Memory) (addr : UInt64) (width : Nat) (endian : Endian) :
    Nat → Nat → UInt64 → Except String UInt64
  | 0, _, accum => .ok accum
  | fuel + 1, index, accum => do
    let address := addr + index.toUInt64
    let some byte := memory[address]? | throw s!"uninitialized byte at {address}"
    let merged := accum ||| (byte.toUInt64 <<< (byteShift endian width index).toUInt64)
    sourceLoadFrom memory addr width endian fuel (index + 1) merged

private def sourceLoadIteration (memory : Memory) (addr : UInt64) (width : Nat) (endian : Endian)
    (index : Nat) (accum : UInt64) : Except String (ForInStep UInt64) := do
  let address := addr + index.toUInt64
  let some byte := memory[address]? | throw s!"uninitialized byte at {address}"
  return .yield (accum ||| (byte.toUInt64 <<< (byteShift endian width index).toUInt64))

private theorem sourceLoadForIn (memory : Memory) (addr : UInt64) (width : Nat) (endian : Endian)
    (fuel index : Nat) (accum : UInt64) :
    forIn (List.range' index fuel) accum (sourceLoadIteration memory addr width endian) =
      sourceLoadFrom memory addr width endian fuel index accum := by
  induction fuel generalizing index accum with
  | zero => rfl
  | succ fuel ih =>
    rw [List.range'_succ, List.forIn_cons, sourceLoadFrom]
    unfold sourceLoadIteration
    dsimp only
    cases memory[addr + index.toUInt64]? with
    | none => rfl
    | some byte => exact ih _ _

/-- `loadBytes` and the byte-by-byte recurrence agree on the accumulated
    word and on the first uninitialized byte, for any width and byte order. -/
theorem veir_loadBytes_eq_sourceLoadFrom (memory : Memory) (addr : UInt64) (width : Nat)
    (endian : Endian) : loadBytes memory addr width endian = sourceLoadFrom memory addr width endian width 0 0 := by
  change ((forIn [:width] (0 : UInt64) (sourceLoadIteration memory addr width endian)) >>= pure) = _
  rw [bind_pure, Std.Legacy.Range.forIn_eq_forIn_range']
  simpa [Std.Legacy.Range.size] using sourceLoadForIn memory addr width endian width 0 0

/-- Every trace triple written after the capacity guard fits in the trace allocation. -/
theorem veir_trace_index_bound (count capacity field : Nat)
    (room : count < capacity) (fieldBound : field < 3) : 3 * count + field < 3 * capacity := by
  omega

end Silmaril.Proofs.Machine.BNIL.VeIRSound
