module

public import Silmaril.Proofs.Machine.BNIL.VeIRRuntimeLoop
public import Silmaril.Proofs.Machine.BNIL.VeIRRuntimeBytes
import all Silmaril.Proofs.Machine.BNIL.VeIRRuntimeBase
import all Silmaril.Proofs.Machine.BNIL.VeIRRuntimeHeader

@[expose] public section

namespace Silmaril.Proofs.Machine.BNIL.VeIRSound

open Silmaril.Machine.BNIL VeIRCore

/-- Names and fixed references used by the load arm of `memoryLoop`. -/
structure LoadLoopCode where
  startZero : Ref
  test : String
  prep : ByteStepCode
  initName : String
  initTest : String
  initOne : Ref
  ready : String
  byteName : String
  extendedName : String
  bitsName : String
  accumName : String

def LoadLoopCode.head (c : LoadLoopCode) : VeIRCore.Block :=
  ⟨"byteLoop", [VeIR.intRef "%index", VeIR.intRef "%accum"],
    #[.bind c.test (.icmp .ult w64 (VeIR.intRef "%index") widthRef)],
    .condBr (VeIR.intRef c.test w1) ⟨"byteStep", []⟩ ⟨"event", []⟩⟩

def LoadLoopCode.start (c : LoadLoopCode) : VeIRCore.Block :=
  ⟨"accessStart", [VeIR.ptrRef "%resolved", VeIR.ptrRef "%resolvedInit"],
    #[], .br ⟨"byteLoop", [c.startZero, c.startZero]⟩⟩

def LoadLoopCode.load (c : LoadLoopCode) : ByteLoadCode :=
  ⟨c.ready, c.byteName, c.extendedName, c.bitsName, c.accumName,
    VeIR.ptrRef (c.prep.names 5), VeIR.intRef (c.prep.names 4), VeIR.intRef (c.prep.names 7)⟩

def LoadLoopCode.check (c : LoadLoopCode) : VeIRCore.Block :=
  ⟨"getByte", [], #[.bind c.initName (.load .i8 (VeIR.ptrRef (c.prep.names 6))),
    .bind c.initTest (.icmp .eq w8 (VeIR.intRef c.initName w8) c.initOne)],
    .condBr (VeIR.intRef c.initTest w1) ⟨c.ready, []⟩ ⟨"trap", []⟩⟩

def LoadLoopCode.temporaryNames (c : LoadLoopCode) : List String :=
  [c.test] ++ (List.finRange 9).map c.prep.names ++
    [c.initName, c.initTest, c.byteName, c.extendedName, c.bitsName, c.accumName]

def LoadLoopCode.writes (c : LoadLoopCode) : List String := c.temporaryNames ++ ["%index", "%accum"]

def LoadLoopCode.fixedRefs (c : LoadLoopCode) : List Ref :=
  [c.prep.zero, c.prep.one, c.prep.three, c.initOne, widthRef, VeIR.intRef "%little", VeIR.intRef "%op",
    VeIR.ptrRef "%resolved", VeIR.ptrRef "%resolvedInit"]

/-- The blocks are drawn from the block map. SSA freshness follows from the
    global definition check once the builder shape has been recovered. -/
structure LoadLoopBlocks (blocks : Blocks) (c : LoadLoopCode) (event trap : VeIRCore.Block) : Prop where
  head : blocks["byteLoop"]? = some c.head
  step : blocks["byteStep"]? = some c.prep.block
  readGuard : blocks["getByte"]? = some c.check
  ready : blocks[c.ready]? = some c.load.block
  eventAt : blocks["event"]? = some event
  eventArgs : event.args = []
  trapAt : blocks["trap"]? = some trap
  trapArgs : trap.args = []
  distinct : c.writes.Nodup
  stable : ∀ r ∈ c.fixedRefs, r.name ∉ c.writes

private theorem loadNames_mem (c : LoadLoopCode) (i : Fin 9) : c.prep.names i ∈ c.temporaryNames := by
  simp [LoadLoopCode.temporaryNames, List.mem_map_of_mem, List.mem_finRange]

private theorem loadNames_disjoint {c : LoadLoopCode} (h : c.writes.Nodup) :
    (c.temporaryNames).Nodup ∧ "%index" ∉ c.temporaryNames ∧ "%accum" ∉ c.temporaryNames := by
  rw [LoadLoopCode.writes, List.nodup_append] at h
  refine ⟨h.1, ?_, ?_⟩
  · intro has
    exact h.2.2 _ has _ (by simp) rfl
  · intro has
    exact h.2.2 _ has _ (by simp) rfl

private theorem loadPrep_injective {c : LoadLoopCode} (h : c.writes.Nodup) : Function.Injective c.prep.names := by
  have tf := (loadNames_disjoint h).1
  simp only [LoadLoopCode.temporaryNames, List.nodup_append, List.nodup_cons, List.nodup_nil] at tf
  have mapNodup := tf.1.2.1
  intro x y eq
  apply Fin.ext
  have hx : x.val < ((List.finRange 9).map c.prep.names).length := by simp
  have hy : y.val < ((List.finRange 9).map c.prep.names).length := by simp
  apply mapNodup.eq_of_getElem_eq hx hy
  simp [List.getElem_map, List.getElem_finRange]
  exact eq

/-- All SSA values outside the given write set retain exactly their former
    entries, including absence and pointer tags. -/
def AccessSSAFrame (writes : List String) (old new : VeIRCore.State) : Prop :=
  ∀ name, name ∉ writes → new.values[name]? = old.values[name]?

private theorem AccessSSAFrame.trans {writes : List String} {a b c : VeIRCore.State}
    (ab : AccessSSAFrame writes a b) (bc : AccessSSAFrame writes b c) : AccessSSAFrame writes a c :=
  fun k h => (bc k h).trans (ab k h)

private theorem AccessSSAFrame.word {writes : List String} {s t : VeIRCore.State} (h : AccessSSAFrame writes s t)
    (r : Ref) (w : Width) (v : UInt64) (stable : r.name ∉ writes) (old : s.integer w r = .ok v) :
    t.integer w r = .ok v := by
  simpa only [VeIRCore.State.integer, VeIRCore.State.lookup, h _ stable] using old

private theorem AccessSSAFrame.pointer {writes : List String} {s t : VeIRCore.State} (h : AccessSSAFrame writes s t)
    (r : Ref) (p : Pointer) (stable : r.name ∉ writes) (old : s.pointer r = .ok p) : t.pointer r = .ok p := by
  simpa only [VeIRCore.State.pointer, VeIRCore.State.lookup, h _ stable] using old

/-- Registers carried unchanged around the load loop. The two loop arguments
    are tracked separately. -/
structure ReadLoopInputs (c : LoadLoopCode) (width : Nat) (endian : Endian)
    (region off flat : Nat) (st : VeIRCore.State) : Prop where
  zero : st.integer w64 c.prep.zero = .ok 0
  one : st.integer w64 c.prep.one = .ok 1
  three : st.integer w64 c.prep.three = .ok 3
  initOne : st.integer w8 c.initOne = .ok 1
  width : st.integer w64 widthRef = .ok width.toUInt64
  little : st.integer w64 (VeIR.intRef "%little") = .ok (truth (endian == .little))
  op : st.integer w64 (VeIR.intRef "%op") = .ok 0
  data : st.pointer (VeIR.ptrRef "%resolved") = .ok ⟨.region region, (off : Int)⟩
  flags : st.pointer (VeIR.ptrRef "%resolvedInit") = .ok ⟨.byteInit, (flat : Int)⟩

private theorem ReadLoopInputs.frame {c : LoadLoopCode} {width : Nat} {endian : Endian}
    {region off flat : Nat} {s t : VeIRCore.State} (x : ReadLoopInputs c width endian region off flat s)
    (stable : ∀ r ∈ c.fixedRefs, r.name ∉ c.writes) (h : AccessSSAFrame c.writes s t) :
    ReadLoopInputs c width endian region off flat t := by
  have read {r : Ref} {w : Width} {word : UInt64} (v : s.integer w r = .ok word) (rAt : r ∈ c.fixedRefs) :=
    h.word r w word (stable r rAt) v
  have ptr {r : Ref} {p : Pointer} (v : s.pointer r = .ok p) (rAt : r ∈ c.fixedRefs) :=
    h.pointer r p (stable r rAt) v
  exact ⟨read x.zero (by simp [LoadLoopCode.fixedRefs]), read x.one (by simp [LoadLoopCode.fixedRefs]),
    read x.three (by simp [LoadLoopCode.fixedRefs]), read x.initOne (by simp [LoadLoopCode.fixedRefs]),
    read x.width (by simp [LoadLoopCode.fixedRefs]), read x.little (by simp [LoadLoopCode.fixedRefs]),
    read x.op (by simp [LoadLoopCode.fixedRefs]), ptr x.data (by simp [LoadLoopCode.fixedRefs]),
    ptr x.flags (by simp [LoadLoopCode.fixedRefs])⟩

private theorem accessAddress_offset (addr base : UInt64) (i : Nat) :
    addr + i.toUInt64 = base + ((addr - base).toNat+i).toUInt64 := by
  change addr + i.toUInt64 = base + UInt64.ofNat ((addr - base).toNat+i)
  rw [UInt64.ofNat_add, UInt64.ofNat_toNat, ← UInt64.add_assoc, UInt64.add_comm base, UInt64.sub_add_cancel]

private theorem liftMemoryMatches {layout : MemoryLayout} {mem : Memory} {s t : VeIRCore.State}
    (h : MemoryMatches layout mem s) (same : t.memory = s.memory) : MemoryMatches layout mem t := by
  intro i r found off inside
  simpa only [backingCell, same] using h i r found off inside

private theorem readLoopGuardName {c : LoadLoopCode} {name : String} (h : name ∉ c.writes) : c.test ≠ name := by
  intro same
  subst name
  exact h (by simp [LoadLoopCode.writes, LoadLoopCode.temporaryNames])

private theorem prepSafe {c : LoadLoopCode} {name : String} (h : name ∉ c.writes) (i : Fin 9) :
    c.prep.names i ≠ name := fun e => h (e ▸ List.mem_append_left _ (loadNames_mem c i))

private theorem checkSafe {c : LoadLoopCode} {name : String} (h : name ∉ c.writes) :
    c.initName ≠ name ∧ c.initTest ≠ name := by
  constructor <;> intro eq <;> subst name <;> exact h (by simp [LoadLoopCode.writes, LoadLoopCode.temporaryNames])

private theorem readSafe {c : LoadLoopCode} {name : String} (h : name ∉ c.writes) : name ∉ c.load.writes := by
  intro found
  exact h (by
    simp only [LoadLoopCode.load, ByteLoadCode.writes, List.mem_cons, List.not_mem_nil, or_false] at found
    rcases found with h | h | h | h | h | h <;> simp [h, LoadLoopCode.writes, LoadLoopCode.temporaryNames])

private theorem prepArgs {c : LoadLoopCode} (h : c.writes.Nodup)
    (stable : ∀ r ∈ c.fixedRefs, r.name ∉ c.writes) :
    ∀ j ref, ref ∈ [c.prep.zero, c.prep.one, c.prep.three, widthRef, VeIR.intRef "%index", VeIR.intRef "%little",
      VeIR.intRef "%op", VeIR.ptrRef "%resolved", VeIR.ptrRef "%resolvedInit"] → c.prep.names j ≠ ref.name := by
  intro j ref member
  by_cases same : ref = VeIR.intRef "%index"
  · subst ref
    intro eq
    change c.prep.names j = "%index" at eq
    exact (loadNames_disjoint h).2.1 (eq ▸ loadNames_mem c j)
  · apply prepSafe (stable ref ?_) j
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with e | e | e | e | e | e | e | e | e
    · simp [e, LoadLoopCode.fixedRefs]
    · simp [e, LoadLoopCode.fixedRefs]
    · simp [e, LoadLoopCode.fixedRefs]
    · simp [e, LoadLoopCode.fixedRefs]
    · exact (same e).elim
    · simp [e, LoadLoopCode.fixedRefs]
    · simp [e, LoadLoopCode.fixedRefs]
    · simp [e, LoadLoopCode.fixedRefs]
    · simp [e, LoadLoopCode.fixedRefs]

private theorem prepOther {c : LoadLoopCode} (h : c.writes.Nodup) (i : Fin 9) (key : String)
    (k : key ∈ [c.initName, c.initTest, c.byteName, c.extendedName, c.bitsName, c.accumName]) : c.prep.names i ≠ key := by
  have d := (loadNames_disjoint h).1
  rw [LoadLoopCode.temporaryNames, List.nodup_append] at d
  exact d.2.2 _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange i))) _ k

private theorem loadFixedArg {c : LoadLoopCode} (h : c.writes.Nodup) (key : String)
    (k : key ∈ c.temporaryNames) : key ≠ "%index" ∧ key ≠ "%accum" :=
  ⟨fun e => (loadNames_disjoint h).2.1 (e ▸ k), fun e => (loadNames_disjoint h).2.2 (e ▸ k)⟩

private theorem guardAccum {c : LoadLoopCode} (h : c.writes.Nodup) : c.test ≠ "%accum" :=
  (loadFixedArg h _ (by simp [LoadLoopCode.temporaryNames])).2

private theorem loadGuardFixed {c : LoadLoopCode} {s t : VeIRCore.State}
    (h : ∀ n, c.test ≠ n → t.values[n]? = s.values[n]?) : AccessSSAFrame c.writes s t :=
  fun key safe => h key (readLoopGuardName safe)

private theorem prepFrame {c : LoadLoopCode} {s t : VeIRCore.State}
    (h : ∀ n, (∀ i, c.prep.names i ≠ n) → t.values[n]? = s.values[n]?) : AccessSSAFrame c.writes s t :=
  fun key safe => h key (prepSafe safe)

private theorem checkFrame {c : LoadLoopCode} {s t : VeIRCore.State}
    (h : ∀ n, c.initName ≠ n → c.initTest ≠ n → t.values[n]? = s.values[n]?) : AccessSSAFrame c.writes s t :=
  fun key safe => h key (checkSafe safe).1 (checkSafe safe).2

private theorem readFrame {c : LoadLoopCode} {s t : VeIRCore.State}
    (h : ∀ n, n ∉ c.load.writes → t.values[n]? = s.values[n]?) : AccessSSAFrame c.writes s t :=
  fun key safe => h key (readSafe safe)

set_option maxHeartbeats 1200000 in
/-- Execute the read arm from the loop header, either reaching `event`
    with the source accumulator or trapping on the first missing byte. -/
theorem veir_load_loop_steps (blocks : Blocks) (arity : Nat) (layout : MemoryLayout) (c : LoadLoopCode)
    (event trap : VeIRCore.Block) (code : LoadLoopBlocks blocks c event trap)
    (mem : Memory) (addr : UInt64) (width : Nat) (endian : Endian) (region : Nat) (r : MemRegion)
    (regionAt : layout.regions[region]? = some r) (contained : r.contains addr width = true) (widthBound : width ≤ 8)
    (st : VeIRCore.State) (startIndex remaining : Nat) (accum : UInt64) (range : startIndex + remaining = width)
    (dataAlloc flagAlloc : Allocation)
    (dataAt : st.memory[Buffer.region region]? = some dataAlloc) (dataKind : dataAlloc.elem = .i8)
    (dataSize : dataAlloc.size = r.size)
    (flagAt : st.memory[Buffer.byteInit]? = some flagAlloc) (flagKind : flagAlloc.elem = .i8)
    (flagSize : layout.totalSize ≤ flagAlloc.size)
    (agrees : MemoryMatches layout mem st)
    (inputs : ReadLoopInputs c width endian region (addr-r.base).toNat
      (regionInitOffset layout region + (addr-r.base).toNat) st)
    (index : st.integer w64 (VeIR.intRef "%index") = .ok startIndex.toUInt64)
    (value : st.integer w64 (VeIR.intRef "%accum") = .ok accum) :
    let expect := sourceLoadFrom mem addr width endian remaining startIndex accum
    let dest := match expect with | .ok _ => event | .error _ => trap
    ∃ fuel next, Steps blocks arity ⟨c.head, 0, st⟩ fuel ⟨dest, 0, next⟩ ∧
      (∀ word, expect = .ok word → next.integer w64 (VeIR.intRef "%accum") = .ok word) ∧
      next.memory = st.memory ∧ AccessSSAFrame c.writes st next := by
  let off := (addr - r.base).toNat
  let flat := regionInitOffset layout region + off
  induction remaining generalizing st startIndex accum with
  | zero =>
    have stop : ¬ startIndex < width := by omega
    obtain ⟨next, ran, memory, values⟩ := veir_byteLoop_guard_steps blocks arity st c.test startIndex width event
      (by omega) (by omega) index inputs.width (by simpa only [stop, ite_false] using code.eventAt) code.eventArgs
    have retained : next.integer w64 (VeIR.intRef "%accum") = .ok accum := by
      simpa only [VeIRCore.State.integer, VeIRCore.State.lookup, VeIR.intRef, values _ (guardAccum code.distinct)] using value
    exact ⟨2, next, ran, fun word h => (Except.ok.inj h) ▸ retained, memory, loadGuardFixed values⟩
  | succ remaining ih =>
    have inside : startIndex < width := by omega
    obtain ⟨s₁, ran₁, heap₁, frame₁⟩ := veir_byteLoop_guard_steps blocks arity st c.test startIndex width c.prep.block
      (by omega) (by omega) index inputs.width (by simpa only [inside, ite_true] using code.step) rfl
    have input₁ := inputs.frame code.stable (loadGuardFixed frame₁)
    have idx₁ : s₁.integer w64 (VeIR.intRef "%index") = .ok startIndex.toUInt64 := by
      have h := (loadFixedArg code.distinct c.test (by simp [LoadLoopCode.temporaryNames])).1
      simpa only [VeIRCore.State.integer, VeIRCore.State.lookup, VeIR.intRef, frame₁ _ h] using index
    have data₁ : s₁.memory[Buffer.region region]? = some dataAlloc := by rwa [heap₁]
    have flags₁ : s₁.memory[Buffer.byteInit]? = some flagAlloc := by rwa [heap₁]
    obtain ⟨s₂, ran₂, amount, dataPtr, flagsPtr, succ, heap₂, frame₂⟩ := veir_byteStep_steps blocks arity s₁ c.prep
      region off flat startIndex width endian false c.check dataAlloc flagAlloc code.readGuard rfl widthBound inside
      (loadPrep_injective code.distinct) (prepArgs code.distinct code.stable) input₁.zero input₁.one input₁.three
      input₁.width idx₁ input₁.little input₁.op input₁.data input₁.flags data₁ dataKind flags₁ flagKind
    have frameTo₂ := (loadGuardFixed frame₁).trans (prepFrame frame₂)
    have input₂ := inputs.frame code.stable frameTo₂
    have mem₂ := heap₂.trans heap₁
    have rBound : off + width ≤ r.size := by
      simpa only [decide_eq_true_eq] using (Bool.and_eq_true_iff.mp contained).2
    have byteBound : off + startIndex < r.size := by omega
    have flagBound : flat + startIndex < flagAlloc.size := by
      have h := regionOffsetWithin layout region r regionAt (off+startIndex) byteBound
      change regionInitOffset layout region + (off+startIndex) < layout.totalSize at h
      dsimp only [flat]
      omega
    have addrAt : addr + startIndex.toUInt64 = r.base + (off + startIndex).toUInt64 :=
      accessAddress_offset addr r.base startIndex
    have initialized := (liftMemoryMatches agrees mem₂) region r regionAt (off+startIndex) byteBound
    have flag : backingCell s₂ .byteInit (flat + startIndex) =
        some (truth (mem[addr+startIndex.toUInt64]?.isSome)) := by
      simpa only [flat, regionInitOffset, Nat.add_assoc, ← addrAt, truth] using initialized.1
    have safe (ref : Ref) (h : ref ∈ c.fixedRefs) : c.initName ≠ ref.name :=
      (checkSafe (code.stable ref h)).1
    cases byteAt : mem[addr+startIndex.toUInt64]? with
    | none =>
      have zeroFlag : backingCell s₂ .byteInit (flat + startIndex) = some (truth false) := by rw [byteAt] at flag; exact flag
      obtain ⟨endState, walked, heap₃, names⟩ := veir_getByte_flag_steps blocks arity s₂ c.load c.initName c.initTest
        (VeIR.ptrRef (c.prep.names 6)) c.initOne (flat+startIndex) flagAlloc false trap flagsPtr
        (mem₂ ▸ flagAt) flagKind flagBound zeroFlag input₂.initOne (safe _ (by simp [LoadLoopCode.fixedRefs]))
        code.trapAt code.trapArgs
      simp only [sourceLoadFrom, byteAt]
      refine ⟨_, endState, ran₁.trans (ran₂.trans walked), ?_, heap₃.trans mem₂, frameTo₂.trans (checkFrame names)⟩
      intro _ impossible
      cases impossible
    | some byte =>
      have oneFlag : backingCell s₂ .byteInit (flat + startIndex) = some (truth true) := by rw [byteAt] at flag; exact flag
      obtain ⟨s₃, readTest, heap₃, names⟩ := veir_getByte_flag_steps blocks arity s₂ c.load c.initName c.initTest
        (VeIR.ptrRef (c.prep.names 6)) c.initOne (flat+startIndex) flagAlloc true c.load.block flagsPtr
        (mem₂ ▸ flagAt) flagKind flagBound oneFlag input₂.initOne (safe _ (by simp [LoadLoopCode.fixedRefs])) code.ready rfl
      have depNames (i : Fin 9) : s₃.values[c.prep.names i]? = s₂.values[c.prep.names i]? :=
        names _ (Ne.symm (prepOther code.distinct _ _ (by simp))) (Ne.symm (prepOther code.distinct _ _ (by simp)))
      have p₃ : s₃.pointer c.load.dataPtr = .ok ⟨.region region, (off+startIndex : Nat)⟩ := by
        change s₃.pointer (VeIR.ptrRef (c.prep.names 5)) = _
        have same : s₃.pointer (VeIR.ptrRef (c.prep.names 5)) = s₂.pointer (VeIR.ptrRef (c.prep.names 5)) := by
          simp only [VeIRCore.State.pointer, VeIRCore.State.lookup, VeIR.ptrRef, depNames]
        rw [same]
        exact dataPtr
      have amt₃ : s₃.integer w64 c.load.amount = .ok (byteShift endian width startIndex).toUInt64 := by
        change s₃.integer w64 (VeIR.intRef (c.prep.names 4)) = _
        have same : s₃.integer w64 (VeIR.intRef (c.prep.names 4)) = s₂.integer w64 (VeIR.intRef (c.prep.names 4)) := by
          simp only [VeIRCore.State.integer, VeIRCore.State.lookup, VeIR.intRef, depNames]
        rw [same]
        exact amount
      have succ₃ : s₃.integer w64 c.load.successor = .ok (startIndex+1).toUInt64 := by
        change s₃.integer w64 (VeIR.intRef (c.prep.names 7)) = _
        have same : s₃.integer w64 (VeIR.intRef (c.prep.names 7)) = s₂.integer w64 (VeIR.intRef (c.prep.names 7)) := by
          simp only [VeIRCore.State.integer, VeIRCore.State.lookup, VeIR.intRef, depNames]
        rw [same]
        exact succ
      have accum₂ : s₂.values["%accum"]? = st.values["%accum"]? :=
        (frame₂ _ (fun j => (loadFixedArg code.distinct _ (loadNames_mem c j)).2)).trans (frame₁ _ (guardAccum code.distinct))
      have accum₃ := (names "%accum" (loadFixedArg code.distinct _ (by simp [LoadLoopCode.temporaryNames])).2
        (loadFixedArg code.distinct _ (by simp [LoadLoopCode.temporaryNames])).2).trans accum₂
      have word₃ : s₃.integer w64 (VeIR.intRef "%accum") = .ok accum := by
        simpa only [VeIRCore.State.integer, VeIRCore.State.lookup, VeIR.intRef, accum₃] using value
      have mem₃ := heap₃.trans mem₂
      have defined : backingCell s₃ (.region region) (off+startIndex) = some byte.toUInt64 := by
        have h := initialized.2 byte (by simpa only [← addrAt] using byteAt)
        simpa only [backingCell, heap₃] using h
      have loadFresh : ∀ n ∈ [c.load.byteName, c.load.extendedName, c.load.bitsName, c.load.accumName], n ≠ c.load.successor.name := by
        intro n h
        apply Ne.symm (prepOther code.distinct 7 n _)
        simp only [LoadLoopCode.load, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with e | e | e | e <;> simp [e]
      obtain ⟨s₄, returned, idx₄, acc₄, heap₄, names₄⟩ := veir_getByte_ready_steps blocks arity s₃ c.load c.head
        dataAlloc (.region region) (off+startIndex) startIndex width endian byte accum widthBound inside
        code.head rfl p₃ (mem₃ ▸ dataAt) dataKind (dataSize ▸ byteBound) defined amt₃ succ₃ word₃ loadFresh
        (Ne.symm (prepOther code.distinct 4 c.byteName (by simp)))
        (Ne.symm (prepOther code.distinct 4 c.extendedName (by simp)))
        (loadFixedArg code.distinct _ (by simp [LoadLoopCode.load, LoadLoopCode.temporaryNames])).2
        (loadFixedArg code.distinct _ (by simp [LoadLoopCode.load, LoadLoopCode.temporaryNames])).2
        (loadFixedArg code.distinct _ (by simp [LoadLoopCode.load, LoadLoopCode.temporaryNames])).2
      have mem₄ := heap₄.trans mem₃
      have saved := frameTo₂.trans ((checkFrame names).trans (readFrame names₄))
      obtain ⟨_, next, walked, word, finalMem, names⟩ := ih s₄ (startIndex+1) _ (by omega)
        (mem₄ ▸ dataAt) (mem₄ ▸ flagAt) (liftMemoryMatches agrees mem₄) (inputs.frame code.stable saved) idx₄ acc₄
      simp only [sourceLoadFrom, byteAt]
      exact ⟨_, next, ran₁.trans (ran₂.trans (readTest.trans (returned.trans walked))), word,
        finalMem.trans mem₄, saved.trans names⟩

/-- Execute the complete load loop from the region resolver's `accessStart`
    frame. The selected destination and accumulator are determined by
    `loadBytes`, including the first uninitialized-byte failure. -/
theorem veir_access_loadBytes_steps (blocks : Blocks) (arity : Nat) (layout : MemoryLayout) (c : LoadLoopCode)
    (event trap : VeIRCore.Block) (code : LoadLoopBlocks blocks c event trap)
    (mem : Memory) (addr : UInt64) (width : Nat) (endian : Endian) (region : Nat) (r : MemRegion)
    (regionAt : layout.regions[region]? = some r) (contained : r.contains addr width = true) (widthBound : width ≤ 8)
    (st : VeIRCore.State) (dataAlloc flagAlloc : Allocation)
    (dataAt : st.memory[Buffer.region region]? = some dataAlloc) (dataKind : dataAlloc.elem = .i8)
    (dataSize : dataAlloc.size = r.size)
    (flagAt : st.memory[Buffer.byteInit]? = some flagAlloc) (flagKind : flagAlloc.elem = .i8)
    (flagSize : layout.totalSize ≤ flagAlloc.size) (agrees : MemoryMatches layout mem st)
    (inputs : ReadLoopInputs c width endian region (addr-r.base).toNat
      (regionInitOffset layout region + (addr-r.base).toNat) st)
    (zero : st.integer w64 c.startZero = .ok 0) :
    let expect := loadBytes mem addr width endian
    let dest := match expect with | .ok _ => event | .error _ => trap
    ∃ fuel next, Steps blocks arity ⟨c.start, 0, st⟩ fuel ⟨dest, 0, next⟩ ∧
      (∀ word, expect = .ok word → next.integer w64 (VeIR.intRef "%accum") = .ok word) ∧
      next.memory = st.memory ∧ AccessSSAFrame c.writes st next := by
  obtain ⟨mid, entered, idx, accum, heap, names⟩ := veir_access_start_steps blocks arity st c.startZero
    c.head code.head rfl zero
  have saved : AccessSSAFrame c.writes st mid := by
    intro name h
    apply names name
    · intro e; subst name; exact h (by simp [LoadLoopCode.writes])
    · intro e; subst name; exact h (by simp [LoadLoopCode.writes])
  obtain ⟨fuel, next, walked, got, same, stable⟩ := veir_load_loop_steps blocks arity layout c event trap code
    mem addr width endian region r regionAt contained widthBound mid 0 width 0 (Nat.zero_add _) dataAlloc flagAlloc
    (heap ▸ dataAt) dataKind dataSize (heap ▸ flagAt) flagKind flagSize (liftMemoryMatches agrees heap)
    (inputs.frame code.stable saved) idx accum
  dsimp only
  rw [veir_loadBytes_eq_sourceLoadFrom]
  exact ⟨1+fuel, next, entered.trans walked, got, same.trans heap, saved.trans stable⟩

end Silmaril.Proofs.Machine.BNIL.VeIRSound
