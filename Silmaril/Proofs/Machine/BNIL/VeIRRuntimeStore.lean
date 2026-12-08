module

public import Silmaril.Proofs.Machine.BNIL.VeIRRuntimeLoad
import all Silmaril.Proofs.Machine.BNIL.VeIRRuntimeLoad
import all Silmaril.Proofs.Machine.BNIL.VeIRRuntimeHeader

@[expose] public section

namespace Silmaril.Proofs.Machine.BNIL.VeIRSound

open Silmaril.Machine.BNIL VeIRCore

/-- Names and fixed references used by the write arm of `memoryLoop`. -/
structure StoreLoopCode where
  startZero : Ref
  test : String
  prep : ByteStepCode
  shiftedName : String
  byteName : String
  initOne : Ref

def StoreLoopCode.head (c : StoreLoopCode) : VeIRCore.Block :=
  ⟨"byteLoop", [VeIR.intRef "%index", VeIR.intRef "%accum"],
    #[.bind c.test (.icmp .ult w64 (VeIR.intRef "%index") widthRef)],
    .condBr (VeIR.intRef c.test w1) ⟨"byteStep", []⟩ ⟨"event", []⟩⟩

def StoreLoopCode.start (c : StoreLoopCode) : VeIRCore.Block :=
  ⟨"accessStart", [VeIR.ptrRef "%resolved", VeIR.ptrRef "%resolvedInit"],
    #[], .br ⟨"byteLoop", [c.startZero, c.startZero]⟩⟩

def StoreLoopCode.put (c : StoreLoopCode) : ByteStoreCode :=
  ⟨c.shiftedName, c.byteName, VeIR.ptrRef (c.prep.names 5), VeIR.ptrRef (c.prep.names 6),
    VeIR.intRef (c.prep.names 4), c.initOne, VeIR.intRef (c.prep.names 7)⟩

def StoreLoopCode.prepNames (c : StoreLoopCode) : List String := (List.finRange 9).map c.prep.names

def StoreLoopCode.writes (c : StoreLoopCode) : List String :=
  [c.test] ++ c.prepNames ++ [c.shiftedName, c.byteName, "%index", "%accum"]

def StoreLoopCode.fixedRefs (c : StoreLoopCode) : List Ref :=
  [c.prep.zero, c.prep.one, c.prep.three, c.initOne, widthRef, VeIR.intRef "%little", VeIR.intRef "%op",
    VeIR.intRef "%data", VeIR.ptrRef "%resolved", VeIR.ptrRef "%resolvedInit"]

structure StoreLoopBlocks (blocks : Blocks) (c : StoreLoopCode) (event : VeIRCore.Block) : Prop where
  head : blocks["byteLoop"]? = some c.head
  step : blocks["byteStep"]? = some c.prep.block
  put : blocks["putByte"]? = some c.put.block
  eventAt : blocks["event"]? = some event
  eventArgs : event.args = []
  distinct : c.writes.Nodup
  stable : ∀ r ∈ c.fixedRefs, r.name ∉ c.writes

structure StoreLoopInputs (c : StoreLoopCode) (width : Nat) (endian : Endian) (word : UInt64)
    (region off flat : Nat) (st : VeIRCore.State) : Prop where
  zero : st.integer w64 c.prep.zero = .ok 0
  one : st.integer w64 c.prep.one = .ok 1
  three : st.integer w64 c.prep.three = .ok 3
  initOne : st.integer w8 c.initOne = .ok 1
  width : st.integer w64 widthRef = .ok width.toUInt64
  little : st.integer w64 (VeIR.intRef "%little") = .ok (truth (endian == .little))
  op : st.integer w64 (VeIR.intRef "%op") = .ok 1
  data : st.integer w64 (VeIR.intRef "%data") = .ok word
  dataPtr : st.pointer (VeIR.ptrRef "%resolved") = .ok ⟨.region region, (off : Int)⟩
  flags : st.pointer (VeIR.ptrRef "%resolvedInit") = .ok ⟨.byteInit, (flat : Int)⟩

private theorem StoreLoopInputs.frame {c : StoreLoopCode} {width : Nat} {endian : Endian} {word : UInt64}
    {region off flat : Nat} {s t : VeIRCore.State} (x : StoreLoopInputs c width endian word region off flat s)
    (stable : ∀ r ∈ c.fixedRefs, r.name ∉ c.writes) (h : AccessSSAFrame c.writes s t) :
    StoreLoopInputs c width endian word region off flat t := by
  have read {r : Ref} {w : Width} {v : UInt64} (atRef : s.integer w r = .ok v) (rAt : r ∈ c.fixedRefs) :=
    h.word r w v (stable r rAt) atRef
  have ptr {r : Ref} {p : Pointer} (atRef : s.pointer r = .ok p) (rAt : r ∈ c.fixedRefs) :=
    h.pointer r p (stable r rAt) atRef
  exact ⟨read x.zero (by simp [StoreLoopCode.fixedRefs]), read x.one (by simp [StoreLoopCode.fixedRefs]),
    read x.three (by simp [StoreLoopCode.fixedRefs]), read x.initOne (by simp [StoreLoopCode.fixedRefs]),
    read x.width (by simp [StoreLoopCode.fixedRefs]), read x.little (by simp [StoreLoopCode.fixedRefs]),
    read x.op (by simp [StoreLoopCode.fixedRefs]), read x.data (by simp [StoreLoopCode.fixedRefs]),
    ptr x.dataPtr (by simp [StoreLoopCode.fixedRefs]), ptr x.flags (by simp [StoreLoopCode.fixedRefs])⟩

/-- Only the selected region and the flat flag allocation can change in
    the store arm. Their shapes and defined-cell coverage stay fixed. -/
structure StoreLoopStorage (layout : MemoryLayout) (region size : Nat) (st : VeIRCore.State) : Prop where
  data : ∃ alloc : Allocation, st.memory[Buffer.region region]? = some alloc ∧ alloc.elem = .i8 ∧
    alloc.size = size ∧ ∀ i < size, (alloc.cells[i]?).isSome = true
  flags : ∃ alloc : Allocation, st.memory[Buffer.byteInit]? = some alloc ∧ alloc.elem = .i8 ∧
    alloc.size = max 1 layout.totalSize ∧ ∀ i < layout.totalSize, (alloc.cells[i]?).isSome = true

def storeSuffix (mem : Memory) (addr : UInt64) (width : Nat) (endian : Endian) (word : UInt64)
    (index remaining : Nat) : Memory :=
  (List.range' index remaining).foldl
    (fun m i => m.insert (addr + i.toUInt64) (byteAt endian width i word)) mem

private theorem storePrepName (c : StoreLoopCode) (i : Fin 9) : c.prep.names i ∈ c.prepNames :=
  List.mem_map_of_mem (List.mem_finRange i)

private theorem storePrep_sep {c : StoreLoopCode} (h : c.writes.Nodup) (i : Fin 9) (name : String)
    (n : name ∈ [c.shiftedName, c.byteName, "%index", "%accum"]) : c.prep.names i ≠ name := by
  rw [StoreLoopCode.writes, List.nodup_append] at h
  exact h.2.2 _ (List.mem_append_right _ (storePrepName c i)) _ n

private theorem storePrep_injective {c : StoreLoopCode} (h : c.writes.Nodup) : Function.Injective c.prep.names := by
  rw [StoreLoopCode.writes, List.nodup_append, List.nodup_append] at h
  have nodup := h.1.2.1
  intro x y eq
  apply Fin.ext
  have hx : x.val < c.prepNames.length := by simp [StoreLoopCode.prepNames]
  have hy : y.val < c.prepNames.length := by simp [StoreLoopCode.prepNames]
  apply nodup.eq_of_getElem_eq hx hy
  simp [StoreLoopCode.prepNames, List.getElem_map, List.getElem_finRange]
  exact eq

private theorem storeSafe {c : StoreLoopCode} {name key : String} (safe : name ∉ c.writes) (mem : key ∈ c.writes) :
    key ≠ name := fun eq => safe (eq ▸ mem)

private theorem storeGuard_sep {c : StoreLoopCode} (h : c.writes.Nodup) (name : String)
    (known : name ∈ [c.shiftedName, c.byteName, "%index", "%accum"]) : c.test ≠ name := by
  rw [StoreLoopCode.writes, List.nodup_append] at h
  exact h.2.2 _ (by simp) _ known

private theorem storePrep_args {c : StoreLoopCode} (h : c.writes.Nodup)
    (stable : ∀ r ∈ c.fixedRefs, r.name ∉ c.writes) :
    ∀ j ref, ref ∈ [c.prep.zero, c.prep.one, c.prep.three, widthRef, VeIR.intRef "%index", VeIR.intRef "%little",
      VeIR.intRef "%op", VeIR.ptrRef "%resolved", VeIR.ptrRef "%resolvedInit"] → c.prep.names j ≠ ref.name := by
  intro j ref p
  by_cases same : ref = VeIR.intRef "%index"
  · subst ref
    exact storePrep_sep h j "%index" (by simp)
  · refine storeSafe (stable ref ?_) (List.mem_append_left _ (List.mem_append_right _ (storePrepName c j)))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at p
    rcases p with e | e | e | e | e | e | e | e | e
    · simp [e, StoreLoopCode.fixedRefs]
    · simp [e, StoreLoopCode.fixedRefs]
    · simp [e, StoreLoopCode.fixedRefs]
    · simp [e, StoreLoopCode.fixedRefs]
    · exact (same e).elim
    · simp [e, StoreLoopCode.fixedRefs]
    · simp [e, StoreLoopCode.fixedRefs]
    · simp [e, StoreLoopCode.fixedRefs]
    · simp [e, StoreLoopCode.fixedRefs]

private theorem storeGuard_frame {c : StoreLoopCode} {s t : VeIRCore.State}
    (frame : ∀ name, c.test ≠ name → t.values[name]? = s.values[name]?) : AccessSSAFrame c.writes s t :=
  fun n h => frame n (storeSafe h (by simp [StoreLoopCode.writes]))

private theorem storePrep_frame {c : StoreLoopCode} {s t : VeIRCore.State}
    (frame : ∀ name, (∀ i, c.prep.names i ≠ name) → t.values[name]? = s.values[name]?) : AccessSSAFrame c.writes s t :=
  fun n h => frame n fun i => storeSafe h (List.mem_append_left _ (List.mem_append_right _ (storePrepName c i)))

private theorem storePut_frame {c : StoreLoopCode} {s t : VeIRCore.State}
    (frame : ∀ name, name ∉ c.put.writes → t.values[name]? = s.values[name]?) : AccessSSAFrame c.writes s t := by
  intro name safe
  apply frame name
  intro bad
  exact safe (List.mem_append_right _ bad)

private theorem storeFresh {c : StoreLoopCode} (h : c.writes.Nodup)
    (stable : ∀ r ∈ c.fixedRefs, r.name ∉ c.writes) :
    ∀ n ∈ [c.put.shiftedName, c.put.byteName], ∀ ref ∈
      [c.put.dataPtr, c.put.initPtr, c.put.one, c.put.successor, VeIR.intRef "%accum"], n ≠ ref.name := by
  intro name named ref member
  have nAt : name ∈ [c.shiftedName, c.byteName, "%index", "%accum"] := by
    exact List.mem_append_left ["%index", "%accum"] (by simpa only [StoreLoopCode.put] using named)
  simp only [List.mem_cons, List.not_mem_nil, or_false, StoreLoopCode.put] at member
  rcases member with e | e | e | e | e
  · exact e ▸ (storePrep_sep h 5 name nAt).symm
  · exact e ▸ (storePrep_sep h 6 name nAt).symm
  · exact e ▸ storeSafe (stable c.initOne (by simp [StoreLoopCode.fixedRefs])) (List.mem_append_right _ nAt)
  · exact e ▸ (storePrep_sep h 7 name nAt).symm
  · rw [StoreLoopCode.writes, List.nodup_append, List.nodup_cons, List.nodup_cons] at h
    simp only [StoreLoopCode.put, List.mem_cons, List.not_mem_nil, or_false] at named
    rcases named with rfl | rfl
    · exact e ▸ fun eq => h.2.1.1 (by simp [eq, VeIR.intRef])
    · exact e ▸ fun eq => h.2.1.2.1 (by simp [eq, VeIR.intRef])

set_option maxHeartbeats 1400000 in
/-- Execute every remaining store iteration. The source uses the same
    ascending address order as the emitted loop, for either endianness. -/
theorem veir_store_loop_steps (blocks : Blocks) (arity : Nat) (layout : MemoryLayout) (c : StoreLoopCode)
    (event : VeIRCore.Block) (code : StoreLoopBlocks blocks c event)
    (mem : Memory) (addr : UInt64) (width : Nat) (endian : Endian) (word : UInt64) (region : Nat) (r : MemRegion)
    (valid : layout.valid = true) (regionAt : layout.regions[region]? = some r)
    (contained : r.contains addr width = true) (widthBound : width ≤ 8)
    (st : VeIRCore.State) (startIndex remaining : Nat) (accum : UInt64) (range : startIndex + remaining = width)
    (storage : StoreLoopStorage layout region r.size st) (agrees : MemoryMatches layout mem st)
    (inputs : StoreLoopInputs c width endian word region (addr-r.base).toNat
      (regionInitOffset layout region + (addr-r.base).toNat) st)
    (index : st.integer w64 (VeIR.intRef "%index") = .ok startIndex.toUInt64)
    (value : st.integer w64 (VeIR.intRef "%accum") = .ok accum) :
    ∃ fuel next, Steps blocks arity ⟨c.head, 0, st⟩ fuel ⟨event, 0, next⟩ ∧
      MemoryMatches layout (storeSuffix mem addr width endian word startIndex remaining) next ∧
      StoreLoopStorage layout region r.size next ∧
      (∀ (b : Buffer), b ≠ .region region → b ≠ .byteInit → next.memory[b]? = st.memory[b]?) ∧
      next.integer w64 (VeIR.intRef "%accum") = .ok accum ∧ AccessSSAFrame c.writes st next := by
  let off := (addr - r.base).toNat
  let flat := regionInitOffset layout region + off
  induction remaining generalizing st mem startIndex with
  | zero =>
    have done : ¬ startIndex < width := by omega
    obtain ⟨next, ran, heap, frame⟩ := veir_byteLoop_guard_steps blocks arity st c.test startIndex width event
      (by omega) (by omega) index inputs.width (by simpa only [done, ite_false] using code.eventAt) code.eventArgs
    have storageNext : StoreLoopStorage layout region r.size next := by cases storage; exact ⟨by simpa only [heap], by simpa only [heap]⟩
    have saved : next.integer w64 (VeIR.intRef "%accum") = .ok accum := by
      have h := frame "%accum" (storeGuard_sep code.distinct _ (by simp))
      simpa only [VeIRCore.State.integer, VeIRCore.State.lookup, VeIR.intRef, h] using value
    exact ⟨2, next, ran, liftMemoryMatches agrees heap, storageNext, fun _ _ _ => by rw [heap], saved, storeGuard_frame frame⟩
  | succ remaining ih =>
    obtain ⟨dataAlloc, dataAt, dataKind, dataSize, dataFull⟩ := storage.data
    obtain ⟨flagAlloc, flagAt, flagKind, flagSize, flagFull⟩ := storage.flags
    have inside : startIndex < width := by omega
    obtain ⟨s₁, walked, heap₁, frame₁⟩ := veir_byteLoop_guard_steps blocks arity st c.test startIndex width c.prep.block
      (by omega) (by omega) index inputs.width (by simpa only [inside, ite_true] using code.step) rfl
    have input₁ := inputs.frame code.stable (storeGuard_frame frame₁)
    have idx₁ : s₁.integer w64 (VeIR.intRef "%index") = .ok startIndex.toUInt64 := by
      have h := storeGuard_sep code.distinct "%index" (by simp)
      simpa only [VeIRCore.State.integer, VeIRCore.State.lookup, VeIR.intRef, frame₁ _ h] using index
    obtain ⟨s₂, prepared, amount, dataPtr, flagPtr, succ, heap₂, frame₂⟩ := veir_byteStep_steps blocks arity s₁ c.prep
      region off flat startIndex width endian true c.put.block dataAlloc flagAlloc code.put rfl widthBound inside
      (storePrep_injective code.distinct) (storePrep_args code.distinct code.stable) input₁.zero input₁.one input₁.three
      input₁.width idx₁ input₁.little input₁.op input₁.dataPtr input₁.flags (heap₁ ▸ dataAt) dataKind (heap₁ ▸ flagAt) flagKind
    have heapTo₂ := heap₂.trans heap₁
    have frameTo₂ := (storeGuard_frame frame₁).trans (storePrep_frame frame₂)
    have input₂ := inputs.frame code.stable frameTo₂
    have rBound : off + width ≤ r.size := by
      simpa only [decide_eq_true_eq] using (Bool.and_eq_true_iff.mp contained).2
    have dataBound : off + startIndex < r.size := by omega
    have flagBound : flat + startIndex < flagAlloc.size := by
      have h := regionOffsetWithin layout region r regionAt (off+startIndex) dataBound
      change regionInitOffset layout region + (off+startIndex) < layout.totalSize at h
      dsimp only [flat]
      rw [flagSize]
      exact Nat.lt_of_lt_of_le (by omega) (Nat.le_max_right _ _)
    have saved : s₂.integer w64 (VeIR.intRef "%accum") = .ok accum := by
      have h := (frame₂ "%accum" (fun j => storePrep_sep code.distinct j "%accum" (by simp))).trans
        (frame₁ "%accum" (storeGuard_sep code.distinct _ (by simp)))
      simpa only [VeIRCore.State.integer, VeIRCore.State.lookup, VeIR.intRef, h] using value
    obtain ⟨s₃, wrote, nextIdx, nextAccum, cells, heapFrame, newData, newFlag, names⟩ := veir_putByte_steps blocks arity s₂
      c.put c.head dataAlloc flagAlloc region (off+startIndex) (flat+startIndex) startIndex width endian word accum
      widthBound inside code.head rfl dataPtr flagPtr (heapTo₂ ▸ dataAt) (heapTo₂ ▸ flagAt)
      dataKind (dataSize ▸ dataBound) flagKind flagBound input₂.data input₂.initOne amount succ saved
      (storeFresh code.distinct code.stable)
    let byte := byteAt endian width startIndex word
    have dataCell : (r.base + (off + startIndex).toUInt64) = addr + startIndex.toUInt64 :=
      (accessAddress_offset addr r.base startIndex).symm
    have stored : MemoryMatches layout (mem.insert (addr + startIndex.toUInt64) byte) s₃ := by
      rw [← dataCell]
      apply veir_store_byte_matches layout mem s₂ s₃ region r (off+startIndex) byte valid regionAt dataBound
        (liftMemoryMatches agrees heapTo₂)
      intro b i
      simpa only [flat, Nat.add_assoc] using cells b i
    have ready : StoreLoopStorage layout region r.size s₃ := by
      refine ⟨⟨_, newData, dataKind, dataSize, ?_⟩, ⟨_, newFlag, flagKind, flagSize, ?_⟩⟩
      · intro i h
        by_cases eq : off + startIndex = i <;> simp [Std.HashMap.getElem?_insert, eq, dataFull i h]
      · intro i h
        by_cases eq : flat + startIndex = i <;> simp [Std.HashMap.getElem?_insert, eq, flagFull i h]
    have savedFrame := frameTo₂.trans (storePut_frame names)
    obtain ⟨_, next, rest, memory, storageNext, untouched, acc, nextFrame⟩ := ih (mem.insert (addr + startIndex.toUInt64) byte)
      s₃ (startIndex+1) (by omega) ready stored (inputs.frame code.stable savedFrame) nextIdx nextAccum
    refine ⟨_, next, walked.trans (prepared.trans (wrote.trans rest)), ?_, storageNext,
      fun b h₁ h₂ => (untouched b h₁ h₂).trans ((heapFrame b h₁ h₂).trans (by rw [heapTo₂])), acc, savedFrame.trans nextFrame⟩
    simpa only [storeSuffix, List.range'_succ, List.foldl_cons] using memory

/-- Start at the resolved address and execute the complete source byte store,
    framing all allocations except the selected region and its byte-init flags. -/
theorem veir_access_storeBytes_steps (blocks : Blocks) (arity : Nat) (layout : MemoryLayout)
    (c : StoreLoopCode) (event : VeIRCore.Block) (code : StoreLoopBlocks blocks c event)
    (mem : Memory) (addr : UInt64) (width : Nat) (endian : Endian) (word : UInt64)
    (region : Nat) (r : MemRegion) (valid : layout.valid = true) (regionAt : layout.regions[region]? = some r)
    (contained : r.contains addr width = true) (widthBound : width ≤ 8)
    (st : VeIRCore.State) (storage : StoreLoopStorage layout region r.size st)
    (agrees : MemoryMatches layout mem st)
    (inputs : StoreLoopInputs c width endian word region (addr-r.base).toNat
      (regionInitOffset layout region + (addr-r.base).toNat) st)
    (zero : st.integer w64 c.startZero = .ok 0) :
    ∃ fuel next, Steps blocks arity ⟨c.start, 0, st⟩ fuel ⟨event, 0, next⟩ ∧
      MemoryMatches layout (storeBytes mem addr width endian word) next ∧
      StoreLoopStorage layout region r.size next ∧
      (∀ (b : Buffer), b ≠ .region region → b ≠ .byteInit → next.memory[b]? = st.memory[b]?) ∧
      next.integer w64 (VeIR.intRef "%accum") = .ok 0 ∧ AccessSSAFrame c.writes st next := by
  obtain ⟨mid, entered, idx, accum, heap, names⟩ := veir_access_start_steps blocks arity st c.startZero
    c.head code.head rfl zero
  have saved : AccessSSAFrame c.writes st mid := by
    intro name h
    apply names name
    · intro e; subst name; exact h (by simp [StoreLoopCode.writes])
    · intro e; subst name; exact h (by simp [StoreLoopCode.writes])
  have ready : StoreLoopStorage layout region r.size mid := by
    cases storage
    exact ⟨by simpa only [heap], by simpa only [heap]⟩
  obtain ⟨fuel, next, walked, wrote, storageNext, untouched, value, frame⟩ := veir_store_loop_steps
    blocks arity layout c event code mem addr width endian word region r valid regionAt contained widthBound
    mid 0 width 0 (Nat.zero_add _) ready (liftMemoryMatches agrees heap) (inputs.frame code.stable saved) idx accum
  have same : storeSuffix mem addr width endian word 0 width = storeBytes mem addr width endian word := by
    simp only [storeSuffix, storeBytes, List.range_eq_range']
  exact ⟨1+fuel, next, entered.trans walked, same ▸ wrote, storageNext,
    fun b h₁ h₂ => (untouched b h₁ h₂).trans (by rw [heap]), value, saved.trans frame⟩

end Silmaril.Proofs.Machine.BNIL.VeIRSound
