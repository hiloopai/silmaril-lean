module

public import Silmaril.Proofs.Machine.BNIL.VeIRRuntimeEvent
public import Silmaril.Proofs.Machine.BNIL.VeIRRuntimeBuilder
public import Silmaril.Proofs.Machine.BNIL.VeIRRuntimeStore
import all Silmaril.Proofs.Machine.BNIL.VeIRRuntimeLoad
import all Silmaril.Proofs.Machine.BNIL.VeIRRuntimeEntry
import all Silmaril.Proofs.Machine.BNIL.VeIRRuntimeBase
import all Silmaril.Proofs.Machine.BNIL.VeIRRuntimeTrace

@[expose] public section

namespace Silmaril.Proofs.Machine.BNIL.VeIRSound

open Silmaril.Machine.BNIL VeIRCore

/-- The six i64 block arguments, already bound on transfer to `access`.
    On stores, `VeIR.emitStore` supplies the width-truncated `data` word. -/
structure RuntimeAccessArgs (st : VeIRCore.State) (addr data : UInt64) (width : Nat)
    (endian : Endian) (op : MemOp) (resume : UInt64) : Prop where
  address : st.integer w64 addrRef = .ok addr
  data : st.integer w64 (VeIR.intRef "%data") = .ok data
  width : st.integer w64 widthRef = .ok width.toUInt64
  little : st.integer w64 (VeIR.intRef "%little") = .ok (truth (endian == .little))
  op : st.integer w64 (VeIR.intRef "%op") = .ok op.code
  resume : st.integer w64 (VeIR.intRef "%resume") = .ok resume

def accessInputNames : List String := ["%address", "%data", "%width", "%little", "%op", "%resume"]

private theorem RuntimeAccessArgs.keep {s t : VeIRCore.State} {addr data resume : UInt64}
    {width : Nat} {endian : Endian} {op : MemOp} (args : RuntimeAccessArgs s addr data width endian op resume)
    (kept : ∀ n ∈ accessInputNames, t.values[n]? = s.values[n]?) :
    RuntimeAccessArgs t addr data width endian op resume := by
  constructor
  · simpa only [VeIRCore.State.integer, VeIRCore.State.lookup, VeIR.intRef, kept "%address" (by decide)] using args.address
  · simpa only [VeIRCore.State.integer, VeIRCore.State.lookup, VeIR.intRef, kept "%data" (by decide)] using args.data
  · simpa only [VeIRCore.State.integer, VeIRCore.State.lookup, VeIR.intRef, kept "%width" (by decide)] using args.width
  · simpa only [VeIRCore.State.integer, VeIRCore.State.lookup, VeIR.intRef, kept "%little" (by decide)] using args.little
  · simpa only [VeIRCore.State.integer, VeIRCore.State.lookup, VeIR.intRef, kept "%op" (by decide)] using args.op
  · simpa only [VeIRCore.State.integer, VeIRCore.State.lookup, VeIR.intRef, kept "%resume" (by decide)] using args.resume

/-- Source computation before recording its single successful access. -/
def accessBytes (layout : MemoryLayout) (mem : Memory) (addr : UInt64) (width : Nat)
    (endian : Endian) (op : MemOp) (data : UInt64) : Except String (Memory × UInt64) := do
  checkAccess layout addr width
  match op with
  | .load => return (mem, ← loadBytes mem addr width endian)
  | .store => return (storeBytes mem addr width endian data, 0)

/-- Syntactic certificates for the region and byte-loop portions of access.
    The two paths share their `accessStart` block and event destination. -/
structure RuntimeAccessBytesCode (setup : VeIR.Output) (layout : MemoryLayout) (blocks : Blocks)
    (event trap : VeIRCore.Block) where
  guards : Nat → RegionGuardCode
  accepts : Nat → RegionAcceptCode
  load : LoadLoopCode
  store : StoreLoopCode
  chain : RegionChainCode setup layout blocks guards (fun i => (accepts i).block (guards i)) trap
  resolve : RegionResolveCode setup layout blocks guards accepts load.start
  start : load.start = store.start
  loadBlocks : LoadLoopBlocks blocks load event trap
  storeBlocks : StoreLoopBlocks blocks store event
  loadZero : EntryConstant setup load.startZero w64 0
  loadPrepZero : EntryConstant setup load.prep.zero w64 0
  loadOne : EntryConstant setup load.prep.one w64 1
  loadThree : EntryConstant setup load.prep.three w64 3
  loadInitOne : EntryConstant setup load.initOne w8 1
  storeZero : EntryConstant setup store.startZero w64 0
  storePrepZero : EntryConstant setup store.prep.zero w64 0
  storeOne : EntryConstant setup store.prep.one w64 1
  storeThree : EntryConstant setup store.prep.three w64 3
  storeInitOne : EntryConstant setup store.initOne w8 1
  regionFrame : ∀ n, RuntimePointerName n ∨ n ∈ accessInputNames →
    (∀ i < layout.regions.length, ∀ j, (guards i).names j ≠ n) ∧
    (∀ i < layout.regions.length, n ∉ (accepts i).writes)
  loopFrame : ∀ n, RuntimePointerName n ∨ n ∈ accessInputNames → n ∉ load.writes ∧ n ∉ store.writes
  poolFrame : ∀ n w v, Instruction.bind n (.const w v) ∈ setup.constantDecls.toList →
    n ∉ load.writes ∧ n ∉ store.writes

def RuntimeAccessBytesCode.entry {setup : VeIR.Output} {layout : MemoryLayout} {blocks : Blocks}
    {event trap : VeIRCore.Block} (_ : RuntimeAccessBytesCode setup layout blocks event trap) : VeIRCore.Block :=
  accessEntry layout

private theorem store_fixed {setup : VeIR.Output} {layout : MemoryLayout} {slots first cap : Nat}
    {region : Nat} {r : MemRegion} {s t : VeIRCore.State} (found : layout.regions[region]? = some r)
    (fixed : RuntimeFixed setup layout slots first cap s) (stored : StoreLoopStorage layout region r.size t)
    (names : ∀ n, RuntimePointerName n → t.values[n]? = s.values[n]?)
    (heap : ∀ b : Buffer, b ≠ .region region → b ≠ .byteInit → t.memory[b]? = s.memory[b]?) :
    RuntimeFixed setup layout slots first cap t := by
  have saved (n : String) (p : Pointer) (known : RuntimePointerName n) (h : s.values[n]? = some (.ptr p)) :
      t.values[n]? = some (.ptr p) := (names n known).trans h
  refine ⟨saved _ _ (.inl (by simp)) fixed.arenaPtr, ?_, saved _ _ (.inl (by simp)) fixed.localInitPtr, ?_,
    (fun i lo hi => saved _ _ (.inr ⟨i, Or.inr (Or.inl rfl)⟩) (fixed.localInitSlots i lo hi)),
    saved _ _ (.inl (by simp)) fixed.tracePtr, ?_, saved _ _ (.inl (by simp)) fixed.byteInitPtr,
    stored.flags, ?_⟩
  · obtain ⟨a, atArena, kind, size, cells⟩ := fixed.arena
    exact ⟨a, (heap .arena (by simp) (by decide)).trans atArena, kind, size,
      fun i hi => ⟨saved _ _ (.inr ⟨i, Or.inl rfl⟩) (cells i hi).1, (cells i hi).2⟩⟩
  · simpa only [heap .localInit (by simp) (by decide)] using fixed.localInit
  · simpa only [heap .trace (by simp) (by decide)] using fixed.trace
  · intro i r' atRegion
    obtain ⟨ptr, alloc⟩ := fixed.regions i r' atRegion
    refine ⟨saved _ _ (.inr ⟨i, Or.inr (Or.inr rfl)⟩) ptr, ?_⟩
    by_cases same : i = region
    · subst i
      rw [found] at atRegion
      cases Option.some.inj atRegion
      exact stored.data
    · simpa only [heap (.region i) (by simpa using same) (by simp)] using alloc

private theorem access_check {layout : MemoryLayout} {addr : UInt64} {width : Nat}
    (pos : 0 < width) (small : width ≤ 8) :
    (checkAccess layout addr width = .ok ()) ↔ (layout.regions.findIdx? (·.contains addr width)).isSome = true := by
  rw [checkAccess]
  simp only [pos, small, decide_true, Bool.true_and]
  rw [MemoryLayout.contains, ← List.findIdx?_isSome]
  split <;> simp_all [pure, Except.pure]

set_option maxHeartbeats 1600000 in
/-- Dispatch and execute the matching byte loop, without yet touching the
    trace. On success, the accumulator and byte memory are those of `accessBytes`.
    Any source access error reaches the semantic trap block. -/
theorem veir_access_bytes_steps {blocks : Blocks} {arity : Nat} {setup : VeIR.Output} {layout : MemoryLayout}
    {slots first cap : Nat} {event trap : VeIRCore.Block}
    (code : RuntimeAccessBytesCode setup layout blocks event trap)
    (st : VeIRCore.State) (mem : Memory) (addr data key : UInt64) (width : Nat) (endian : Endian) (op : MemOp)
    (valid : layout.valid = true) (total : layout.totalSize < 2^63) (pos : 0 < width) (small : width ≤ 8)
    (args : RuntimeAccessArgs st addr data width endian op key)
    (live : ConstantsLive setup st) (fixed : RuntimeFixed setup layout slots first cap st)
    (memory : MemoryMatches layout mem st) :
    let result := accessBytes layout mem addr width endian op data
    let dest := match result with | .ok _ => event | .error _ => trap
    ∃ fuel next, Steps blocks arity ⟨code.entry, 0, st⟩ fuel ⟨dest, 0, next⟩ ∧
      ConstantsLive setup next ∧ RuntimeFixed setup layout slots first cap next ∧
      RuntimeAccessArgs next addr data width endian op key ∧
      (∀ bytes word, result = .ok (bytes, word) →
        MemoryMatches layout bytes next ∧ next.integer w64 (VeIR.intRef "%accum") = .ok word) ∧
      (∀ b : Buffer, b = .arena ∨ b = .trace ∨ b = .localInit → next.memory[b]? = st.memory[b]?) := by
  dsimp only
  let pred := fun r : MemRegion => r.contains addr width
  cases empty : layout.regions with
  | nil =>
    have h : (layout.regions.findIdx? pred).isSome = false := by simp [empty]
    have fail : ∃ e, checkAccess layout addr width = .error e := by
      cases actual : checkAccess layout addr width with
      | ok value => cases value; rw [(access_check pos small).mp actual] at h; cases h
      | error e => exact ⟨e, rfl⟩
    obtain ⟨e, fail⟩ := fail
    have one := veir_access_empty_steps blocks arity st trap code.chain.trapAt code.chain.trapArgs
    simp only [accessBytes, fail, bind, Except.bind]
    exact ⟨1, st, by simpa only [RuntimeAccessBytesCode.entry, accessEntry, empty, List.isEmpty_nil, ite_true] using one,
      live, fixed, args, (fun _ _ impossible => by cases impossible), fun _ _ => rfl⟩
  | cons r rs =>
    have nonempty : 0 < layout.regions.length := by simp [empty]
    have notEmpty : layout.regions.isEmpty = false := by simp [empty]
    obtain ⟨fuel, mid, resolved, selected, heap, midLive, names⟩ := veir_access_resolve_steps setup layout blocks arity
      code.guards code.accepts code.load.start trap code.chain code.resolve st addr width nonempty total pos (by omega)
      args.address args.width live slots first cap fixed
    have midFixed := runtime_fixed_values fixed (t := mid) (fun n h => names n (code.regionFrame n (.inl h)).1
      (code.regionFrame n (.inl h)).2) heap
    have midArgs := args.keep (t := mid) (fun n h => names n (code.regionFrame n (.inr h)).1 (code.regionFrame n (.inr h)).2)
    have midMem := liftMemoryMatches memory heap
    have ran : Steps blocks arity ⟨code.entry, 0, st⟩ fuel
        ⟨if (layout.regions.findIdx? pred).isSome then code.load.start else trap, 0, mid⟩ := by
      simpa only [RuntimeAccessBytesCode.entry, accessEntry, notEmpty, Bool.false_eq_true, ite_false] using resolved
    cases located : layout.regions.findIdx? pred with
    | none =>
      have fail : ∃ e, checkAccess layout addr width = .error e := by
        cases actual : checkAccess layout addr width with
        | ok value =>
          cases value
          have h := (access_check pos small).mp actual
          rw [show layout.regions.findIdx? (·.contains addr width) = none from located] at h
          cases h
        | error e => exact ⟨e, rfl⟩
      obtain ⟨e, fail⟩ := fail
      simp only [accessBytes, fail, bind, Except.bind]
      exact ⟨fuel, mid, by simpa only [located, Option.isSome_none, Bool.false_eq_true, ite_false] using ran,
        midLive, midFixed, midArgs, (fun _ _ impossible => by cases impossible), fun _ _ => by rw [heap]⟩
    | some i =>
      have found : layout.regions.findIdx? (·.contains addr width) = some i := located
      obtain ⟨region, regionAt, contained, dataPtr, flagPtr⟩ := selected i found
      have check : checkAccess layout addr width = .ok () := (access_check pos small).2 (by rw [found]; rfl)
      have entered : Steps blocks arity ⟨code.entry, 0, st⟩ fuel ⟨code.load.start, 0, mid⟩ := by
        simpa only [located, Option.isSome_some, ite_true] using ran
      let off := (addr - region.base).toNat
      let flat := regionInitOffset layout i + off
      have ptr : mid.pointer (VeIR.ptrRef "%resolved") = .ok ⟨.region i, (off : Int)⟩ := runtime_pointer _ _ _ dataPtr
      have flags : mid.pointer (VeIR.ptrRef "%resolvedInit") = .ok ⟨.byteInit, (flat : Int)⟩ := runtime_pointer _ _ _ flagPtr
      obtain ⟨_, dataAlloc, dataAt, dataKind, dataSize, dataFull⟩ := midFixed.regions i region regionAt
      obtain ⟨flagAlloc, flagAt, flagKind, flagSize, flagFull⟩ := midFixed.byteInit
      have untouched (b : Buffer) (h : b = .arena ∨ b = .trace ∨ b = .localInit) : b ≠ .region i ∧ b ≠ .byteInit := by
        rcases h with rfl | rfl | rfl <;> simp
      cases op with
      | load =>
        obtain ⟨remaining, next, loop, result, noHeap, frame⟩ := veir_access_loadBytes_steps blocks arity layout code.load
          event trap code.loadBlocks mem addr width endian i region regionAt contained small mid dataAlloc flagAlloc dataAt
          dataKind dataSize flagAt flagKind (flagSize ▸ Nat.le_max_right _ _) midMem
          ⟨code.loadPrepZero.read midLive, code.loadOne.read midLive, code.loadThree.read midLive,
            code.loadInitOne.read midLive, midArgs.width, midArgs.little, midArgs.op, ptr, flags⟩ (code.loadZero.read midLive)
        have nextLive : ConstantsLive setup next := by
          intro n w v h
          simpa only [VeIRCore.State.integer, VeIRCore.State.lookup, VeIR.intRef, frame _ (code.poolFrame n w v h).1] using midLive n w v h
        have nextFixed := runtime_fixed_values midFixed (fun n h => frame n (code.loopFrame n (.inl h)).1) noHeap
        have nextArgs := midArgs.keep (fun n h => frame n (code.loopFrame n (.inr h)).1)
        simp only [accessBytes, check, bind, Except.bind, pure, Except.pure]
        cases h : loadBytes mem addr width endian with
        | error err =>
          exact ⟨_, next, entered.trans (by simpa only [h] using loop), nextLive, nextFixed, nextArgs,
            (fun _ _ impossible => by cases impossible), fun _ _ => by rw [noHeap, heap]⟩
        | ok v =>
          refine ⟨_, next, entered.trans (by simpa only [h] using loop), nextLive, nextFixed, nextArgs, ?_,
            fun _ _ => by rw [noHeap, heap]⟩
          intro bytes word eq
          cases Except.ok.inj eq
          exact ⟨liftMemoryMatches midMem noHeap, result v h⟩
      | store =>
        obtain ⟨remaining, next, loop, wrote, storage, same, accum, frame⟩ := veir_access_storeBytes_steps blocks arity layout
          code.store event code.storeBlocks mem addr width endian data i region valid regionAt contained small mid
          ⟨⟨dataAlloc, dataAt, dataKind, dataSize, dataFull⟩, ⟨flagAlloc, flagAt, flagKind, flagSize, flagFull⟩⟩ midMem
          ⟨code.storePrepZero.read midLive, code.storeOne.read midLive, code.storeThree.read midLive,
            code.storeInitOne.read midLive, midArgs.width, midArgs.little, midArgs.op, midArgs.data, ptr, flags⟩ (code.storeZero.read midLive)
        have nextLive : ConstantsLive setup next := by
          intro n w v h
          simpa only [VeIRCore.State.integer, VeIRCore.State.lookup, VeIR.intRef, frame _ (code.poolFrame n w v h).2] using midLive n w v h
        have nextFixed := store_fixed regionAt midFixed storage (fun n h => frame n (code.loopFrame n (.inl h)).2) same
        have nextArgs := midArgs.keep (fun n h => frame n (code.loopFrame n (.inr h)).2)
        simp only [accessBytes, check, bind, Except.bind, pure, Except.pure]
        refine ⟨fuel + remaining, next, entered.trans (by simpa only [code.start] using loop), nextLive, nextFixed, nextArgs,
          ?_, fun b h => (same b (untouched b h).1 (untouched b h).2).trans (by rw [heap])⟩
        intro bytes word eq
        cases Except.ok.inj eq
        exact ⟨wrote, accum⟩

/-- The access loop, event emitter and continuation network in one block map. -/
structure RuntimeAccessCode (setup : VeIR.Output) (layout : MemoryLayout) (cap : Nat)
    (blocks : Blocks) (resumes : Array String) where
  write : VeIRCore.Block
  trap : VeIRCore.Block
  event : RuntimeEventCode setup cap blocks write trap ((VeIR.Dispatch.build resumes 0 resumes.size).entryBlock "dispatch")
  bytes : RuntimeAccessBytesCode setup layout blocks event.event trap
  accessAt : blocks["access"]? = some bytes.entry
  dispatchAt : ∀ b ∈ (VeIR.Dispatch.build resumes 0 resumes.size).blocks "dispatch", blocks[b.label]? = some b
  dispatchConstants : ∀ n w v, Instruction.bind n (.const w v) ∈ setup.constantDecls.toList →
    DispatchPreserved (VeIR.Dispatch.build resumes 0 resumes.size) "dispatch" n
  dispatchPointers : ∀ n, RuntimePointerName n →
    DispatchPreserved (VeIR.Dispatch.build resumes 0 resumes.size) "dispatch" n
  eventResume : ("%resume" ≠ event.testName ∧ "%resume" ≠ event.countName) ∧
    (∀ j, event.preamble.names j ≠ "%resume") ∧ "%resume" ∉ event.suffix.writes

set_option maxHeartbeats 1600000 in
/-- Execute a complete memory operation from `access` to its original resume
    block or the semantic trap block. Each transition here is a successful
    VeIR interpreter step, including both kinds of semantic failure. -/
theorem veir_access_steps_of_code {blocks : Blocks} {arity : Nat} {setup : VeIR.Output} {layout : MemoryLayout}
    {slots first cap : Nat} {resumes : Array String} (code : RuntimeAccessCode setup layout cap blocks resumes)
    (st : VeIRCore.State) (mem : Memory) (tr : Array RuntimeEvent) (addr data key inv : UInt64)
    (width : Nat) (endian : Endian) (op : MemOp) (target : String) (dest : VeIRCore.Block)
    (valid : layout.valid = true) (total : layout.totalSize < 2^63) (capBound : cap * 3 < 2^63)
    (limit : resumes.size < 2^64) (pos : 0 < width) (small : width ≤ 8) (room : VeIR.memoryResultSlot < slots)
    (args : RuntimeAccessArgs st addr data width endian op key)
    (index : resumes[key.toNat]? = some target) (found : blocks[target]? = some dest) (noArgs : dest.args = [])
    (live : ConstantsLive setup st) (fixed : RuntimeFixed setup layout slots first cap st)
    (memory : MemoryMatches layout mem st) (trace : TraceMatches cap tr st)
    (invAt : backingCell st .arena VeIR.invocationSlot = some inv) :
    match accessBytes layout mem addr width endian op data with
    | .error _ => ∃ fuel next, Steps blocks arity ⟨code.bytes.entry, 0, st⟩ fuel ⟨code.trap, 0, next⟩ ∧
        ConstantsLive setup next ∧ RuntimeFixed setup layout slots first cap next
    | .ok (bytes, accum) =>
      if tr.size < cap then
        let ev : RuntimeEvent := ⟨inv, op, addr, width, if op == .store then data else accum⟩
        ∃ fuel next, Steps blocks arity ⟨code.bytes.entry, 0, st⟩ fuel ⟨dest, 0, next⟩ ∧
          ConstantsLive setup next ∧ RuntimeFixed setup layout slots first cap next ∧
          MemoryMatches layout bytes next ∧ TraceMatches cap (tr.push ev) next ∧
          backingCell next .arena VeIR.memoryResultSlot = some ev.value ∧
          (∀ i, i ≠ VeIR.traceCountSlot → i ≠ VeIR.memoryResultSlot →
            backingCell next .arena i = backingCell st .arena i) ∧
          ∀ i, backingCell next .localInit i = backingCell st .localInit i
      else ∃ fuel next, Steps blocks arity ⟨code.bytes.entry, 0, st⟩ fuel ⟨code.trap, 0, next⟩ ∧
        ConstantsLive setup next ∧ RuntimeFixed setup layout slots first cap next := by
  obtain ⟨fuel, mid, walked, midLive, midFixed, midArgs, midMem, same⟩ := veir_access_bytes_steps
    (arity := arity) (event := code.event.event) code.bytes st mem addr data key width endian op
    valid total pos small args live fixed memory
  cases result : accessBytes layout mem addr width endian op data with
  | error e =>
    exact ⟨fuel, mid, by simpa only [result] using walked, midLive, midFixed⟩
  | ok pair =>
    obtain ⟨bytes, accum⟩ := pair
    have ran : Steps blocks arity ⟨code.bytes.entry, 0, st⟩ fuel ⟨code.event.event, 0, mid⟩ := by
      simpa only [result] using walked
    obtain ⟨byteMem, value⟩ := midMem bytes accum result
    have readCell (b : Buffer) (i : Nat) (h : b = .arena ∨ b = .trace ∨ b = .localInit) :
        backingCell mid b i = backingCell st b i := by simp only [backingCell, same b h]
    have midTrace : TraceMatches cap tr mid := by
      refine ⟨trace.1, ?_, ?_⟩
      · simpa only [readCell .arena _ (Or.inl rfl)] using trace.2.1
      · intro k h
        simpa only [readCell .trace _ (Or.inr (Or.inl rfl))] using trace.2.2 k h
    have midInv : backingCell mid .arena VeIR.invocationSlot = some inv :=
      (readCell .arena _ (Or.inl rfl)).trans invAt
    obtain ⟨spent, recorded, eventSteps, traceLive, traceFixed, traceMem, pushed, arena, localInit, frame⟩ :=
      veir_event_steps (arity := arity) code.event mid bytes tr op addr data accum inv width midLive midFixed midTrace
        byteMem room capBound midInv midArgs.address midArgs.width midArgs.op midArgs.data value
    by_cases h : tr.size < cap
    · let ev : RuntimeEvent := ⟨inv, op, addr, width, if op == .store then data else accum⟩
      obtain ⟨newTrace, resultSlot⟩ := pushed h
      have resumeKept := frame "%resume" code.eventResume.1 code.eventResume.2.1 code.eventResume.2.2
      have resume : recorded.integer w64 (VeIR.intRef "%resume") = .ok key := by
        simpa only [VeIRCore.State.integer, VeIRCore.State.lookup, VeIR.intRef, resumeKept] using midArgs.resume
      obtain ⟨tailFuel, next, go, afterLive, afterFixed, afterMem, afterTrace, heap, _⟩ := veir_resume_invariant_steps
        blocks arity resumes setup layout slots first cap recorded bytes (tr.push ev) key target dest limit code.dispatchAt resume
        index found noArgs traceLive traceFixed traceMem newTrace code.dispatchConstants code.dispatchPointers
      simp only [h, ite_true]
      refine ⟨fuel + spent + tailFuel, next, (ran.trans (by simpa only [h, ite_true] using eventSteps)).trans go,
        afterLive, afterFixed, afterMem, afterTrace, ?_, ?_, ?_⟩
      · simpa only [backingCell, heap] using resultSlot
      · intro i notCount notResult
        exact (show backingCell next .arena i = backingCell recorded .arena i by simp only [backingCell, heap]).trans
          ((arena i notCount notResult).trans (readCell .arena i (Or.inl rfl)))
      · intro i
        exact (show backingCell next .localInit i = backingCell recorded .localInit i by simp only [backingCell, heap]).trans
          ((localInit i).trans (readCell .localInit i (Or.inr (Or.inr rfl))))
    · simp only [h, ite_false]
      exact ⟨_, recorded, ran.trans (by simpa only [h, ite_false] using eventSteps), traceLive, traceFixed⟩

end Silmaril.Proofs.Machine.BNIL.VeIRSound
