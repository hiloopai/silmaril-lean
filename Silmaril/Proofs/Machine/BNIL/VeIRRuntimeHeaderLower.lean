module

public import Silmaril.Proofs.Machine.BNIL.VeIRRuntimeEntryCode
import all Silmaril.Proofs.Machine.BNIL.VeIRRuntimeEntryCode
import all Silmaril.Proofs.Machine.BNIL.VeIRRuntimeBuilder
import all Silmaril.Proofs.Machine.BNIL.VeIRRuntimeNormalize
import all Silmaril.Proofs.Machine.BNIL.VeIRBuilder
import all Silmaril.Proofs.Machine.BNIL.VeIRCFG

@[expose] public section

namespace Silmaril.Proofs.Machine.BNIL.VeIRSound

open Silmaril.Machine.BNIL VeIRCore

/-! ## Entry emission and hoisted operands -/

private def entryArenaName (i : Nat) : String := s!"%slot{i}"
private def entryFlagName (i : Nat) : String := s!"%slot_init{i}"

private theorem entryArenaRange (slots : Nat) (s t : VeIR.Output)
    (run : (forIn ([:slots] : Std.Legacy.Range) PUnit.unit (entryNamedGepStep entryArenaName "%arena" .i64)).run s = .ok (PUnit.unit, t)) :
    ∃ items : List (Nat × Option Ref), items.map Prod.fst = List.range slots ∧
      EntryAppends s t (items.map fun (i, r) => (EntryAction.pointer (entryArenaName i) "%arena" .arena .i64 i r).instruction) ∧
      ∀ item ∈ items, EntryGepLiteral t item.1 item.2 := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at run
  change (forIn (List.range' 0 ((slots - 0 + 1 - 1) / 1) 1) PUnit.unit (entryNamedGepStep entryArenaName "%arena" .i64)).run s = _ at run
  simp only [Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, ← List.range_eq_range'] at run
  obtain ⟨items, index, appended, operands⟩ := veir_entry_named_geps _ _ .arena _ _ _ _ run
  exact ⟨items, index, appended, operands⟩

private theorem entryFlagRange (first slots : Nat) (s t : VeIR.Output)
    (run : (forIn ([first:slots] : Std.Legacy.Range) PUnit.unit (entryNamedGepStep entryFlagName "%local_init" .i8)).run s = .ok (PUnit.unit, t)) :
    ∃ items : List (Nat × Option Ref), items.map Prod.fst = List.range' first (slots - first) ∧
      EntryAppends s t (items.map fun (i, r) => (EntryAction.pointer (entryFlagName i) "%local_init" .localInit .i8 i r).instruction) ∧
      ∀ item ∈ items, EntryGepLiteral t item.1 item.2 := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at run
  change (forIn (List.range' first ((slots - first + 1 - 1) / 1) 1) PUnit.unit (entryNamedGepStep entryFlagName "%local_init" .i8)).run s = _ at run
  simp only [Nat.add_sub_cancel, Nat.div_one] at run
  obtain ⟨items, index, appended, operands⟩ := veir_entry_named_geps _ _ .localInit _ _ _ _ run
  exact ⟨items, index, appended, operands⟩

/-- The full annotated entry prefix, separated from the arena zeroing suffix
    and the trace-clearing loop. -/
private structure EmittedEntry (layout : MemoryLayout) (slots first cap : Nat) where
  arenaSize : Ref
  traceSize : Ref
  totalBytes : Ref
  zeroWord : Ref
  zeroByte : Ref
  arenaOffsets : List (Nat × Option Ref)
  flags : List (Nat × Option Ref)
  regions : List (EntryRegionCode zeroByte)
  arenaRange : arenaOffsets.map Prod.fst = List.range slots
  flagRange : flags.map Prod.fst = List.range' first (slots - first)
  regionOrder : regions.map (fun c => (c.region, c.index)) = layout.regions.zipIdx
  byteOrder : ∀ c ∈ regions, c.bytes.map Sigma.fst = List.range c.region.size
  flatOffsets : regions.map (·.flat) = (layout.regions.zipIdx.scanl (fun n row => n + row.1.size) 0).dropLast

private def EmittedEntry.actions {layout : MemoryLayout} {slots first cap : Nat} (c : EmittedEntry layout slots first cap) :
    List EntryAction :=
  [.allocate "%arena" .arena .i64 c.arenaSize slots] ++
    c.arenaOffsets.map (fun (i, r) => .pointer s!"%slot{i}" "%arena" .arena .i64 i r) ++
    [.allocate "%local_init" .localInit .i8 c.arenaSize slots] ++
    c.flags.map (fun (i, r) => .pointer s!"%slot_init{i}" "%local_init" .localInit .i8 i r) ++
    [.allocate "%trace" .trace .i64 c.traceSize (max 1 (cap * 3)),
      .allocate "%byte_init" .byteInit .i8 c.totalBytes (max 1 layout.totalSize)] ++
    c.regions.flatMap EntryRegionCode.actions

private def entryArenaSlots (slots : Nat) : VeIR.Emit PUnit :=
  forIn ([:slots] : Std.Legacy.Range) PUnit.unit (entryNamedGepStep entryArenaName "%arena" .i64)

private def entryLocalSlots (first slots : Nat) : VeIR.Emit PUnit :=
  forIn ([first:slots] : Std.Legacy.Range) PUnit.unit (entryNamedGepStep entryFlagName "%local_init" .i8)

private def entryRegionSlots (layout : MemoryLayout) (zero : Ref) : VeIR.Emit Nat :=
  forIn layout.regions.zipIdx 0 (entryRegionStep zero)

private def entryWordStores (slots : Nat) (zero : Ref) : VeIR.Emit PUnit :=
  forIn ([:slots] : Std.Legacy.Range) PUnit.unit (entryZeroWord zero)

private def entryAllocations (layout : MemoryLayout) (slots cap : Nat) : VeIR.Emit (Ref × Ref) := do
  VeIR.begin "entry"
  let arenaSize ← VeIR.lit slots
  VeIR.bindNamed "%arena" (.alloca .arena .i64 arenaSize)
  let _ ← entryArenaSlots slots
  VeIR.bindNamed "%local_init" (.alloca .localInit .i8 arenaSize)
  let first := (← get).firstLocalSlot
  let _ ← entryLocalSlots first slots
  let traceCount ← VeIR.lit (cap * 3)
  let traceSize ← VeIR.lit (max 1 (cap * 3))
  VeIR.bindNamed "%trace" (.alloca .trace .i64 traceSize)
  let zero ← VeIR.lit 0
  let zeroByte ← VeIR.constant 0 8
  let totalBytes ← VeIR.lit (max 1 layout.totalSize)
  VeIR.bindNamed "%byte_init" (.alloca .byteInit .i8 totalBytes)
  let _ ← entryRegionSlots layout zeroByte
  let _ ← entryWordStores slots zero
  VeIR.branch "clear" [zero]
  return (zero, traceCount)

private theorem entryRegionSlots_eq (layout : MemoryLayout) (zeroByte : Ref) :
    entryRegionSlots layout zeroByte = forIn layout.regions.zipIdx 0 (fun (x : MemRegion × Nat) off => do
        let (r, i) := x
        let len ← VeIR.lit r.size
        VeIR.bindNamed s!"%r{i}" (.alloca (.region i) .i8 len)
        for j in [:r.size] do
          VeIR.store zeroByte (← VeIR.gep (VeIR.ptrRef s!"%r{i}") .i8 j) .i8
          VeIR.store zeroByte (← VeIR.gep (VeIR.ptrRef "%byte_init") .i8 (off + j)) .i8
        return .yield (off + r.size)) := by
  unfold entryRegionSlots
  congr 1
  funext row offset
  rcases row with ⟨r,i⟩
  have eq : (fun j (_ : PUnit) => do
      entryZeroByte s!"%r{i}" j zeroByte
      entryZeroByte "%byte_init" (offset + j) zeroByte
      pure (ForInStep.yield PUnit.unit) : Nat → PUnit → VeIR.Emit (ForInStep PUnit)) =
    (fun j _ => do
      VeIR.store zeroByte (← VeIR.gep (VeIR.ptrRef s!"%r{i}") .i8 j) .i8
      VeIR.store zeroByte (← VeIR.gep (VeIR.ptrRef "%byte_init") .i8 (offset + j)) .i8
      pure (ForInStep.yield PUnit.unit)) := by
    funext j _
    simp only [entryZeroByte, bind_assoc]
  unfold entryRegionStep
  dsimp only
  rw [eq]

private theorem entryHeader_split (layout : MemoryLayout) (slots cap : Nat) (start : String) :
    VeIR.header layout slots cap start = (entryAllocations layout slots cap >>= fun (zero, count) => clearTail zero count start) := by
  simp only [VeIR.header, entryAllocations, entryArenaSlots, entryLocalSlots, entryRegionSlots_eq, entryWordStores,
    clearTail, bind_assoc, pure_bind]
  rfl

private structure EntryOperands {layout : MemoryLayout} {slots first cap : Nat}
    (c : EmittedEntry layout slots first cap) (traceCount : Ref) (s : VeIR.Output) : Prop where
  arena : s.constants[(64, slots.toUInt64)]? = some c.arenaSize
  trace : s.constants[(64, (max 1 (cap * 3)).toUInt64)]? = some c.traceSize
  bytes : s.constants[(64, (max 1 layout.totalSize).toUInt64)]? = some c.totalBytes
  zeroWord : s.constants[(64, (0 : UInt64))]? = some c.zeroWord
  zeroByte : s.constants[(8, (0 : UInt64))]? = some c.zeroByte
  traceCount : s.constants[(64, (cap * 3).toUInt64)]? = some traceCount
  slots : ∀ item ∈ c.arenaOffsets, EntryGepLiteral s item.1 item.2
  flags : ∀ item ∈ c.flags, EntryGepLiteral s item.1 item.2
  regions : ∀ r ∈ c.regions, s.constants[(64, r.region.size.toUInt64)]? = some r.len ∧
    ∀ byte ∈ r.bytes, EntryGepLiteral s byte.1 byte.2.dataOffset ∧ EntryGepLiteral s (r.flat + byte.1) byte.2.initOffset

private theorem EntryOperands.keep {layout : MemoryLayout} {slots first cap : Nat}
    {c : EmittedEntry layout slots first cap} {traceCount : Ref} {s t : VeIR.Output}
    (e : ∀ (key : Nat × UInt64) (r : Ref), s.constants[key]? = some r → t.constants[key]? = some r)
    (h : EntryOperands c traceCount s) : EntryOperands c traceCount t := by
  have gep {i : Nat} {r : Option Ref} (h : EntryGepLiteral s i r) : EntryGepLiteral t i r := by
    cases r with
    | none => exact h
    | some ref => exact e _ _ h
  refine ⟨e _ _ h.arena, e _ _ h.trace, e _ _ h.bytes, e _ _ h.zeroWord, e _ _ h.zeroByte, e _ _ h.traceCount,
    fun x hx => gep (h.slots x hx), fun x hx => gep (h.flags x hx), ?_⟩
  intro r hr
  obtain ⟨count, get⟩ := h.regions r hr
  exact ⟨e _ _ count, fun b hb => ⟨gep (get b hb).1, gep (get b hb).2⟩⟩

private def entryWordStoresBody (slots : Nat) (zero : Ref) : List Instruction :=
  (List.range slots).map fun i => .store .i64 zero (VeIR.ptrRef s!"%slot{i}")

private theorem entryNamedGepStepEffect (names : Nat → String) (base : String) (e : Element) (i : Nat) (u : PUnit) :
    BuilderEffect (entryNamedGepStep names base e i u) := by
  refine effectBind ?_ fun _ => effectBind (effectAdd _) fun _ => effectPure _
  unfold VeIR.gepOp
  split
  · exact effectPure _
  · exact effectBind (effectLit _) fun _ => effectPure _

private theorem entrySlotsEffect (r : Std.Legacy.Range) (names : Nat → String) (base : String) (e : Element) :
    BuilderEffect (forIn r PUnit.unit (entryNamedGepStep names base e)) :=
  effectRange _ _ _ (entryNamedGepStepEffect names base e)

private theorem entryWordStoresEffect (slots : Nat) (zero : Ref) : BuilderEffect (entryWordStores slots zero) :=
  effectRange _ _ _ fun _ _ => effectBind (effectStoreWord _ _ _) fun _ => effectPure _

private theorem entryClose (s t : VeIR.Output) (zero : Ref) (i : Nat) (b : VeIR.DraftBlock)
    (pos : s.point = i) (atBlock : s.blocks[i]? = some b)
    (run : (VeIR.branch "clear" [zero]).run s = .ok ((), t)) :
    t.blocks[i]? = some {b with term := some (.br ⟨"clear", [zero]⟩)} := by
  cases Except.ok.inj run
  simp [Array.getElem?_modify, pos, atBlock]

private theorem entryShapeAt {s began beforeBranch cut : VeIR.Output} {xs : List Instruction} {zero : Ref}
    (opened : (VeIR.begin "entry").run s = .ok ((), began))
    (appended : EntryAppends began beforeBranch xs)
    (closed : (VeIR.branch "clear" [zero]).run beforeBranch = .ok ((), cut)) :
    cut.blocks[s.blocks.size]? = some ⟨"entry", [], xs.toArray, some (.br ⟨"clear", [zero]⟩)⟩ := by
  have point : began.point = s.blocks.size := by cases Except.ok.inj opened; rfl
  have first : began.blocks[began.point]? = some ⟨"entry", [], #[], none⟩ := by
    cases Except.ok.inj opened
    exact Array.getElem?_push_size
  have pos := appended.point.trans point
  have built := appended.block _ first
  have located : beforeBranch.blocks[s.blocks.size]? = some ⟨"entry", [], xs.toArray, none⟩ := by
    simpa only [pos, Array.empty_append] using built
  exact entryClose _ _ _ _ _ pos located closed

set_option maxHeartbeats 700000 in
private theorem entryAllocations_emitted (layout : MemoryLayout) (slots cap : Nat) (s cut : VeIR.Output)
    (zero traceCount : Ref)
    (run : (entryAllocations layout slots cap).run s = .ok ((zero, traceCount), cut)) :
    ∃ c : EmittedEntry layout slots s.firstLocalSlot cap,
      c.zeroWord = zero ∧ EntryOperands c traceCount cut ∧
      cut.blocks[s.blocks.size]? = some ⟨"entry", [],
        (c.actions.map EntryAction.instruction ++ entryWordStoresBody slots zero).toArray,
        some (.br ⟨"clear", [zero]⟩)⟩ := by
  unfold entryAllocations at run
  rw [StateT.run_bind] at run
  obtain ⟨⟨opened, began⟩, opening, run⟩ := veir_except_bind_ok run
  cases opened
  rw [StateT.run_bind] at run
  obtain ⟨⟨arenaSize, arenaCount⟩, cnt, run⟩ := veir_except_bind_ok run
  rw [StateT.run_bind] at run
  obtain ⟨⟨_, arena⟩, arenaAlloc, run⟩ := veir_except_bind_ok run
  rw [StateT.run_bind] at run
  obtain ⟨⟨arenaUnit, arenaEnd⟩, arenaLoop, run⟩ := veir_except_bind_ok run
  cases arenaUnit
  obtain ⟨arenaOffsets, arenaRange, arenaCode, arenaOperands⟩ := entryArenaRange slots arena arenaEnd arenaLoop
  rw [StateT.run_bind] at run
  obtain ⟨⟨_, localInit⟩, localAlloc, run⟩ := veir_except_bind_ok run
  rw [StateT.run_bind, StateT.run_get] at run
  simp only [pure_bind] at run
  have ea := (effectApplied cnt (effectLit _)).trans (effectApplied arenaAlloc (effectAdd _))
  have eb := effectApplied arenaLoop (entrySlotsEffect _ _ _ _)
  have ec := effectApplied localAlloc (effectAdd _)
  have pools := ((effectApplied opening (effectBegin _ _)).trans (ea.trans (eb.trans ec))).firstLocalSlot
  rw [StateT.run_bind] at run
  obtain ⟨⟨flagUnit, flagEnd⟩, flagLoop, run⟩ := veir_except_bind_ok run
  cases flagUnit
  obtain ⟨flags, flagRange, flagCode, flagOperands⟩ := entryFlagRange localInit.firstLocalSlot slots localInit flagEnd flagLoop
  rw [StateT.run_bind] at run
  obtain ⟨⟨traceCount', traceCountEnd⟩, traceCountRun, run⟩ := veir_except_bind_ok run
  rw [StateT.run_bind] at run
  obtain ⟨⟨traceSize, traceSizeEnd⟩, traceSizeRun, run⟩ := veir_except_bind_ok run
  rw [StateT.run_bind] at run
  obtain ⟨⟨_, traceEnd⟩, traceAlloc, run⟩ := veir_except_bind_ok run
  rw [StateT.run_bind] at run
  obtain ⟨⟨zeroWord, zeroEnd⟩, zeroRun, run⟩ := veir_except_bind_ok run
  rw [StateT.run_bind] at run
  obtain ⟨⟨zeroByte, byteEnd⟩, byteRun, run⟩ := veir_except_bind_ok run
  rw [StateT.run_bind] at run
  obtain ⟨⟨totalBytes, totalEnd⟩, totalRun, run⟩ := veir_except_bind_ok run
  rw [StateT.run_bind] at run
  obtain ⟨⟨_, byteInit⟩, byteAlloc, run⟩ := veir_except_bind_ok run
  rw [StateT.run_bind] at run
  obtain ⟨⟨final, regionEnd⟩, regionRun, run⟩ := veir_except_bind_ok run
  obtain ⟨regions, regionOrder, flats, regionCode, regionOperands⟩ := veir_entry_regions zeroByte layout.regions.zipIdx 0 final _ _ regionRun
  rw [StateT.run_bind] at run
  obtain ⟨⟨storeUnit, afterStores⟩, zeroStores, run⟩ := veir_except_bind_ok run
  cases storeUnit
  rw [StateT.run_bind] at run
  obtain ⟨⟨closedUnit, beforeClear⟩, closed, returnRun⟩ := veir_except_bind_ok run
  cases closedUnit
  have returned : (zeroWord, traceCount') = (zero, traceCount) ∧ beforeClear = cut := by
    exact Prod.mk.inj (Except.ok.inj returnRun)
  obtain ⟨refs, rfl⟩ := returned
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj refs
  let c : EmittedEntry layout slots s.firstLocalSlot cap :=
    ⟨arenaSize, traceSize, totalBytes, zeroWord, zeroByte, arenaOffsets, flags, regions, arenaRange,
      pools ▸ flagRange, regionOrder, (fun x h => (regionOperands x h).1), flats⟩
  have static := (entryLiteral _ _ _ _ _ cnt).trans (entryAppend _ _ _ arenaAlloc)
  have static := static.trans arenaCode
  have static := static.trans (entryAppend _ _ _ localAlloc)
  have static := static.trans flagCode
  have static := static.trans (entryLiteral _ _ _ _ _ traceCountRun)
  have static := static.trans (entryLiteral _ _ _ _ _ traceSizeRun)
  have static := static.trans (entryAppend _ _ _ traceAlloc)
  have static := static.trans (entryLiteral _ _ _ _ _ zeroRun)
  have static := static.trans (entryLiteral _ _ _ _ _ byteRun)
  have static := static.trans (entryLiteral _ _ _ _ _ totalRun)
  have static := static.trans (entryAppend _ _ _ byteAlloc)
  have static := static.trans regionCode
  have writes := veir_entry_zero_word_suffix zeroWord slots _ _ zeroStores
  have appended : EntryAppends began afterStores (c.actions.map EntryAction.instruction ++ entryWordStoresBody slots zeroWord) := by
    simpa only [entryWordStoresBody, List.nil_append, List.append_nil, List.map_append, List.map_cons, List.map_nil,
      c, EmittedEntry.actions, entryArenaName, entryFlagName, EntryAction.instruction, List.append_assoc, List.map_map,
      Function.comp_def, List.cons_append] using static.trans writes
  refine ⟨c, rfl, ?_, entryShapeAt opening appended closed⟩
  have effectRegion := effectApplied regionRun (effectForIn _ _ _ fun row _ off => entryRegionStepEffect zeroByte row off)
  have cutEffect := (effectApplied zeroStores (entryWordStoresEffect slots zeroWord)).trans (effectApplied closed (effectBranch _ _))
  have fromBytes := (effectApplied byteAlloc (effectAdd _)).trans (effectRegion.trans cutEffect)
  have fromByteZero := (effectApplied totalRun (effectLit _)).trans fromBytes
  have fromWordZero := (effectApplied byteRun (effectConstant _ _)).trans fromByteZero
  have fromTrace := (effectApplied zeroRun (effectLit _)).trans fromWordZero
  have fromTraceSize := (effectApplied traceAlloc (effectAdd _)).trans fromTrace
  have fromCount := (effectApplied traceSizeRun (effectLit _)).trans fromTraceSize
  have fromFlags := (effectApplied traceCountRun (effectLit _)).trans fromCount
  have fromArena := ec.trans ((effectApplied flagLoop (entrySlotsEffect _ _ _ _)).trans fromFlags)
  have fromArenaCount := (effectApplied arenaAlloc (effectAdd _)).trans (eb.trans fromArena)
  exact ⟨fromArenaCount.cache _ _ (constant_cached_of_run _ _ w64 _ _ cnt),
    fromTraceSize.cache _ _ (constant_cached_of_run _ _ w64 _ _ traceSizeRun),
    fromBytes.cache _ _ (constant_cached_of_run _ _ w64 _ _ totalRun),
    fromWordZero.cache _ _ (constant_cached_of_run _ _ w64 _ _ zeroRun),
    fromByteZero.cache _ _ (constant_cached_of_run _ _ w8 _ _ byteRun),
    fromCount.cache _ _ (constant_cached_of_run _ _ w64 _ _ traceCountRun),
    fun item h => EntryGepLiteral.keep fromArena (arenaOperands item h),
    fun item h => EntryGepLiteral.keep fromFlags (flagOperands item h),
    fun row h => ⟨cutEffect.cache _ _ (regionOperands row h).2.1, fun byte hb =>
      ⟨EntryGepLiteral.keep cutEffect ((regionOperands row h).2.2 byte hb).1,
       EntryGepLiteral.keep cutEffect ((regionOperands row h).2.2 byte hb).2⟩⟩⟩

/-! ## Ordered entry dependencies and layout coverage -/

/-- The data dependencies of an entry instruction. Fresh names and
    distinct allocations are checked separately on the complete entry. -/
private def EntryInputs (setup : VeIR.Output) (past : List EntryAction) : EntryAction → Prop
  | .allocate _ _ _ count size => size < 2^64 ∧ EntryConstant setup count w64 size.toUInt64
  | .pointer _ base b elem i offset => EntryHasPointer past base ⟨b, 0⟩ ∧
      (∃ size, EntryHasAllocation past b elem size) ∧
      match offset with
      | none => i < 2^31
      | some r => i < 2^63 ∧ EntryConstant setup r w64 i.toUInt64
  | .zeroByte name b i zero => EntryHasPointer past name ⟨b, (i : Int)⟩ ∧ EntryConstant setup zero w8 0 ∧
      ∃ size, EntryHasAllocation past b .i8 size ∧ i < size

private theorem EntryHasPointer.mono {s t : List EntryAction} {name : String} {ptr : Pointer}
    (h : EntryHasPointer s name ptr) (inc : ∀ x ∈ s, x ∈ t) : EntryHasPointer t name ptr := by
  obtain ⟨x, hx, p⟩ := h
  exact ⟨x, inc x hx, p⟩

private theorem EntryHasAllocation.mono {s t : List EntryAction} {b : Buffer} {e : Element} {n : Nat}
    (h : EntryHasAllocation s b e n) (inc : ∀ x ∈ s, x ∈ t) : EntryHasAllocation t b e n := by
  obtain ⟨x, hx, p⟩ := h
  exact ⟨x, inc x hx, p⟩

private theorem EntryInputs.mono {setup : VeIR.Output} {before past : List EntryAction} {act : EntryAction}
    (inputs : EntryInputs setup before act) (inc : ∀ x ∈ before, x ∈ past) : EntryInputs setup past act := by
  cases act with
  | allocate => exact inputs
  | pointer => exact ⟨inputs.1.mono inc, ⟨_, inputs.2.1.choose_spec.mono inc⟩, inputs.2.2⟩
  | zeroByte =>
    obtain ⟨ptr, zero, size, alloc, bound⟩ := inputs
    exact ⟨ptr.mono inc, zero, size, alloc.mono inc, bound⟩

private def EntryOrdered (setup : VeIR.Output) (base actions : List EntryAction) : Prop :=
  ∀ prefixActions act rest, actions = prefixActions ++ act :: rest → EntryInputs setup (base ++ prefixActions) act

private theorem EntryOrdered.nil (setup : VeIR.Output) (base : List EntryAction) : EntryOrdered setup base [] := by
  intro prefixActions act rest eq
  cases prefixActions <;> cases eq

private theorem EntryOrdered.cons {setup : VeIR.Output} {base xs : List EntryAction} {x : EntryAction}
    (head : EntryInputs setup base x) (tail : EntryOrdered setup (base ++ [x]) xs) :
    EntryOrdered setup base (x :: xs) := by
  intro prefixActions act rest eq
  cases prefixActions with
  | nil => cases eq; simpa only [List.append_nil] using head
  | cons y ys =>
    obtain ⟨rfl, h⟩ := List.cons.inj eq
    simpa only [List.append_assoc, List.singleton_append] using tail ys act rest h

private theorem EntryOrdered.append {setup : VeIR.Output} {base xs ys : List EntryAction}
    (left : EntryOrdered setup base xs) (right : EntryOrdered setup (base ++ xs) ys) :
    EntryOrdered setup base (xs ++ ys) := by
  induction xs generalizing base with
  | nil => simpa only [List.nil_append, List.append_nil] using right
  | cons x xs ih =>
    refine EntryOrdered.cons (by simpa only [List.append_nil] using left [] x xs rfl) ?_
    apply ih
    · intro pre act rest eq
      simpa only [List.append_assoc, List.singleton_append] using left (x :: pre) act rest (congrArg (x :: ·) eq)
    · simpa only [List.append_assoc, List.singleton_append] using right

private theorem EntryOrdered.each {setup : VeIR.Output} {base xs : List EntryAction}
    (independent : ∀ x ∈ xs, EntryInputs setup base x) : EntryOrdered setup base xs := by
  intro pre act rest eq
  apply EntryInputs.mono (independent act (by rw [eq]; exact List.mem_append_right _ (List.mem_cons_self)))
  exact fun _ h => List.mem_append_left _ h

private theorem EntryOrdered.flatMap {α : Type} {setup : VeIR.Output} {base : List EntryAction}
    (xs : List α) (actions : α → List EntryAction)
    (h : ∀ x ∈ xs, ∀ pre, EntryOrdered setup (base ++ pre) (actions x)) :
    EntryOrdered setup base (xs.flatMap actions) := by
  induction xs generalizing base with
  | nil => exact EntryOrdered.nil _ _
  | cons x xs ih =>
    apply EntryOrdered.append
    · simpa only [List.append_nil] using h x List.mem_cons_self []
    · exact ih (fun x hx pre => by
        rw [List.append_assoc]
        exact h x (List.mem_cons_of_mem _ hx) _)

private theorem pointerAllocation {base : List EntryAction} {name : String} {b : Buffer} {e : Element}
    {count : Ref} {size : Nat} (member : EntryAction.allocate name b e count size ∈ base) :
    EntryHasPointer base name ⟨b, 0⟩ ∧ EntryHasAllocation base b e size :=
  ⟨⟨_, member, rfl⟩, ⟨_, member, rfl⟩⟩

private theorem entryConstant_of_cache (setup : VeIR.Output) (declared : ConstantsDeclared setup)
    (w : Width) (word : UInt64) (ref : Ref) (cached : setup.constants[(w.bits, word)]? = some ref)
    (bounded : word.toNat < 2^w.bits) : EntryConstant setup ref w word := by
  obtain ⟨width, hw, ty, member⟩ := declared _ _ _ cached
  have eq : width = w := by cases width; cases w; simp_all
  subst width
  simpa only [veir_mask_small _ _ bounded] using
    (show EntryConstant setup ref w (mask w.bits (mask w.bits word)) from ⟨ty, _, member, rfl⟩)

private theorem entryWord_of_cache (setup : VeIR.Output) (declared : ConstantsDeclared setup)
    {word : UInt64} {ref : Ref} (cached : setup.constants[(64, word)]? = some ref) :
    EntryConstant setup ref w64 word :=
  entryConstant_of_cache setup declared w64 word ref cached (by simpa only [show w64.bits = 64 by rfl] using word.toNat_lt)

private theorem entryOffset_of_cache {setup : VeIR.Output} (declared : ConstantsDeclared setup)
    {i : Nat} {r : Option Ref} (h : EntryGepLiteral setup i r) (bound : i < 2^63) :
    match r with
    | none => i < 2^31
    | some ref => i < 2^63 ∧ EntryConstant setup ref w64 i.toUInt64 := by
  cases r with
  | none => exact h
  | some ref => exact ⟨bound, entryWord_of_cache setup declared h⟩

private inductive EntryRows (zero : Ref) : Nat → Nat → List MemRegion → List (EntryRegionCode zero) → Prop where
  | nil (i flat : Nat) : EntryRows zero i flat [] []
  | cons {i flat : Nat} {r : MemRegion} {rs : List MemRegion} {cs : List (EntryRegionCode zero)}
      (count : Ref) (bytes : List ((off : Nat) × EntryRegionByteCode i flat off zero))
      (tail : EntryRows zero (i + 1) (flat + r.size) rs cs) :
      EntryRows zero i flat (r :: rs) (⟨r, i, flat, count, bytes⟩ :: cs)

private theorem EntryRows.of_maps {zero : Ref} (i flat : Nat) (rs : List MemRegion) (cs : List (EntryRegionCode zero))
    (pairs : cs.map (fun c => (c.region, c.index)) = rs.zipIdx i)
    (offsets : cs.map (·.flat) = ((rs.zipIdx i).scanl (fun n row => n + row.1.size) flat).dropLast) :
    EntryRows zero i flat rs cs := by
  induction rs generalizing i flat cs with
  | nil =>
    cases cs with
    | nil => exact .nil _ _
    | cons _ _ => simp at pairs
  | cons r rs ih =>
    cases cs with
    | nil => simp [List.zipIdx_cons] at pairs
    | cons c cs =>
      rcases c with ⟨region, index, off, len, bytes⟩
      simp only [List.zipIdx_cons, List.map_cons, List.cons.injEq, Prod.mk.injEq] at pairs
      obtain ⟨⟨rfl, rfl⟩, pairs⟩ := pairs
      simp only [List.zipIdx_cons, List.scanl_cons, List.map_cons,
        List.dropLast_cons_of_ne_nil (by simp : (List.scanl (fun n row => n + row.1.size) (flat + region.size) (rs.zipIdx (index + 1))) ≠ []),
        List.cons.injEq] at offsets
      obtain ⟨rfl, offsets⟩ := offsets
      exact .cons len bytes (ih _ _ _ pairs offsets)

private theorem foldlSize_ge (rs : List MemRegion) (start : Nat) :
    start ≤ rs.foldl (fun n r => n + r.size) start := by
  induction rs generalizing start with
  | nil => exact Nat.le_refl _
  | cons r rs ih => exact Nat.le_trans (Nat.le_add_right start r.size) (ih (start + r.size))

private theorem EntryRows.each {zero : Ref} {i flat : Nat} {rs : List MemRegion} {cs : List (EntryRegionCode zero)}
    (rows : EntryRows zero i flat rs cs) (r : EntryRegionCode zero) (member : r ∈ cs) :
    r.flat + r.region.size ≤ rs.foldl (fun n a => n + a.size) flat := by
  induction rows with
  | nil => simp at member
  | cons _ _ _ ih =>
    rcases List.mem_cons.mp member with h | h
    · cases h
      simp only [List.foldl_cons]
      exact foldlSize_ge _ _
    · exact ih h

private theorem byteIndex_of_cover {zero : Ref} (r : EntryRegionCode zero)
    (cover : r.bytes.map Sigma.fst = List.range r.region.size) (off : Nat) (bound : off < r.region.size) :
    ∃ b ∈ r.bytes, b.1 = off := by
  have h : off ∈ r.bytes.map Sigma.fst := cover ▸ List.mem_range.mpr bound
  exact List.mem_map.mp h

private theorem rowDataZero {zero : Ref} (r : EntryRegionCode zero) (byte : (off : Nat) × EntryRegionByteCode r.index r.flat off zero)
    (h : byte ∈ r.bytes) : EntryHasZero r.actions (.region r.index) byte.1 := by
  refine ⟨.zeroByte byte.2.dataName (.region r.index) byte.1 zero, ?_, rfl⟩
  exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨byte, h, by simp [EntryRegionByteCode.actions]⟩)

private theorem rowFlagZero {zero : Ref} (r : EntryRegionCode zero) (byte : (off : Nat) × EntryRegionByteCode r.index r.flat off zero)
    (h : byte ∈ r.bytes) : EntryHasZero r.actions .byteInit (r.flat + byte.1) := by
  refine ⟨.zeroByte byte.2.initName .byteInit (r.flat + byte.1) zero, ?_, rfl⟩
  exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨byte, h, by simp [EntryRegionByteCode.actions]⟩)

private theorem EntryRows.flagCoverage {zero : Ref} {i flat : Nat} {rs : List MemRegion} {cs : List (EntryRegionCode zero)}
    (rows : EntryRows zero i flat rs cs) (cover : ∀ r ∈ cs, r.bytes.map Sigma.fst = List.range r.region.size)
    (j : Nat) (lo : flat ≤ j) (hi : j < rs.foldl (fun n a => n + a.size) flat) :
    EntryHasZero (cs.flatMap EntryRegionCode.actions) .byteInit j := by
  induction rows with
  | nil => simp at hi; omega
  | @cons n start r rs cs count bytes tail ih =>
    let row : EntryRegionCode zero := ⟨r, n, start, count, bytes⟩
    by_cases inside : j < start + r.size
    · obtain ⟨b, mem, idx⟩ := byteIndex_of_cover row (cover row List.mem_cons_self) (j - start) (by dsimp [row]; omega)
      have position : row.flat + b.1 = j := by dsimp [row] at idx ⊢; omega
      obtain ⟨x, member, done⟩ := rowFlagZero row b mem
      exact ⟨x, List.mem_flatMap.mpr ⟨row, List.mem_cons_self, member⟩, position ▸ done⟩
    · obtain ⟨x, mem, done⟩ := ih (fun r hr => cover r (List.mem_cons_of_mem _ hr)) (by omega) hi
      exact ⟨x, by rw [List.flatMap_cons]; exact List.mem_append_right _ mem, done⟩

private theorem prefixedRows {layout : MemoryLayout} {slots first cap : Nat}
    (c : EmittedEntry layout slots first cap) : EntryRows c.zeroByte 0 0 layout.regions c.regions :=
  EntryRows.of_maps _ _ _ _ c.regionOrder c.flatOffsets

private theorem emittedPlan {layout : MemoryLayout} {slots first cap : Nat} (c : EmittedEntry layout slots first cap) :
    EntryLayoutPlan layout slots first cap c.actions := by
  let a := EntryAction.allocate "%arena" .arena .i64 c.arenaSize slots
  let l := EntryAction.allocate "%local_init" .localInit .i8 c.arenaSize slots
  let t := EntryAction.allocate "%trace" .trace .i64 c.traceSize (max 1 (cap * 3))
  let b := EntryAction.allocate "%byte_init" .byteInit .i8 c.totalBytes (max 1 layout.totalSize)
  have aMem : a ∈ c.actions := by simp [a, EmittedEntry.actions]
  have lMem : l ∈ c.actions := by simp [l, EmittedEntry.actions]
  have tMem : t ∈ c.actions := by simp [t, EmittedEntry.actions]
  have bMem : b ∈ c.actions := by simp [b, EmittedEntry.actions]
  have rowMem (x : EntryAction) (h : x ∈ c.regions.flatMap EntryRegionCode.actions) : x ∈ c.actions := by
    simp [EmittedEntry.actions, h]
  refine ⟨(pointerAllocation aMem).1, (pointerAllocation aMem).2, ?_, (pointerAllocation lMem).1,
    (pointerAllocation lMem).2, ?_, (pointerAllocation tMem).1, (pointerAllocation tMem).2,
    (pointerAllocation bMem).1, (pointerAllocation bMem).2, ?_, ?_⟩
  · intro i small
    obtain ⟨⟨index, ref⟩, mem, rfl⟩ := List.mem_map.mp (c.arenaRange ▸ List.mem_range.mpr small)
    let act := EntryAction.pointer s!"%slot{index}" "%arena" .arena .i64 index ref
    exact ⟨act, by
      have placed := List.mem_map_of_mem (f := fun (i, r) =>
        EntryAction.pointer s!"%slot{i}" "%arena" .arena .i64 i r) mem
      simp only [EmittedEntry.actions, List.mem_append]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr placed)))), rfl⟩
  · intro i lo hi
    have listed : i ∈ List.range' first (slots - first) := List.mem_range'_1.mpr ⟨lo, by omega⟩
    have mapped : i ∈ c.flags.map Prod.fst := c.flagRange ▸ listed
    obtain ⟨⟨index, ref⟩, mem, rfl⟩ := List.mem_map.mp mapped
    let act := EntryAction.pointer s!"%slot_init{index}" "%local_init" .localInit .i8 index ref
    exact ⟨act, by
      have placed := List.mem_map_of_mem (f := fun (i, r) =>
        EntryAction.pointer s!"%slot_init{i}" "%local_init" .localInit .i8 i r) mem
      simp only [EmittedEntry.actions, List.mem_append]
      exact Or.inl (Or.inl (Or.inr placed)), rfl⟩
  · intro j inside
    obtain ⟨act, mem, done⟩ := (prefixedRows c).flagCoverage c.byteOrder j (Nat.zero_le _) inside
    exact ⟨act, rowMem _ mem, done⟩
  · intro i r atRegion
    have listed : (r, i) ∈ layout.regions.zipIdx := by
      apply List.mem_of_getElem? (i := i)
      simp [List.getElem?_zipIdx, atRegion]
    have mapped : (r, i) ∈ c.regions.map (fun row => (row.region, row.index)) := c.regionOrder ▸ listed
    obtain ⟨row, mem, same⟩ := List.mem_map.mp mapped
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    let alloc := EntryAction.allocate s!"%r{row.index}" (.region row.index) .i8 row.len row.region.size
    have allocMem : alloc ∈ c.actions := rowMem _ (List.mem_flatMap.mpr ⟨row, mem, List.mem_cons_self⟩)
    refine ⟨(pointerAllocation allocMem).1, (pointerAllocation allocMem).2, ?_⟩
    intro off bound
    obtain ⟨byte, byteMem, eq⟩ := byteIndex_of_cover row (c.byteOrder row mem) off bound
    obtain ⟨act, clearMem, result⟩ := rowDataZero row byte byteMem
    exact ⟨act, rowMem _ (List.mem_flatMap.mpr ⟨row, mem, clearMem⟩), eq ▸ result⟩

private theorem entryAllocationInputs {setup : VeIR.Output} {base : List EntryAction} {name : String}
    {buffer : Buffer} {elem : Element} {count : Ref} {size : Nat}
    (fits : size < 2^64) (operand : EntryConstant setup count w64 size.toUInt64) :
    EntryOrdered setup base [.allocate name buffer elem count size] :=
  EntryOrdered.cons ⟨fits, operand⟩ (EntryOrdered.nil _ _)

private theorem entrySlotInputs {setup : VeIR.Output} {base : List EntryAction} (name : Nat → String) (root : String)
    (buf : Buffer) (elem : Element) (items : List (Nat × Option Ref)) (len : Nat) (count : Ref)
    (declared : ConstantsDeclared setup) (rootAt : EntryAction.allocate root buf elem count len ∈ base)
    (operands : ∀ item ∈ items, EntryGepLiteral setup item.1 item.2)
    (bounds : ∀ item ∈ items, item.1 < 2^63) :
    EntryOrdered setup base (items.map fun (i, r) => .pointer (name i) root buf elem i r) := by
  apply EntryOrdered.each
  intro act h
  obtain ⟨⟨i, r⟩, mem, rfl⟩ := List.mem_map.mp h
  exact ⟨(pointerAllocation rootAt).1, ⟨len, (pointerAllocation rootAt).2⟩,
    entryOffset_of_cache declared (operands _ mem) (bounds _ mem)⟩

private theorem entryByteInputs {setup : VeIR.Output} {base : List EntryAction} {region flat off flags : Nat}
    {zero count flagCount : Ref} (byte : EntryRegionByteCode region flat off zero) (size : Nat)
    (allocated : EntryAction.allocate s!"%r{region}" (.region region) .i8 count size ∈ base)
    (flagAlloc : EntryAction.allocate "%byte_init" .byteInit .i8 flagCount flags ∈ base)
    (offBound : off < size) (flatBound : flat + off < flags) (encoding : flags ≤ 2^63)
    (dataBound : off < 2^63) (declared : ConstantsDeclared setup) (zeroRead : EntryConstant setup zero w8 0)
    (addrRead : EntryGepLiteral setup off byte.dataOffset)
    (flagRead : EntryGepLiteral setup (flat + off) byte.initOffset) :
    EntryOrdered setup base byte.actions := by
  let dataPtr := EntryAction.pointer byte.dataName s!"%r{region}" (.region region) .i8 off byte.dataOffset
  let dataZero := EntryAction.zeroByte byte.dataName (.region region) off zero
  let initPtr := EntryAction.pointer byte.initName "%byte_init" .byteInit .i8 (flat + off) byte.initOffset
  let dataBase := base ++ [dataPtr]
  let initBase := dataBase ++ [dataZero]
  change EntryOrdered setup base (dataPtr :: dataZero :: initPtr :: _)
  refine EntryOrdered.cons ⟨(pointerAllocation allocated).1, ⟨size, (pointerAllocation allocated).2⟩,
    entryOffset_of_cache declared addrRead dataBound⟩ ?_
  refine EntryOrdered.cons ⟨⟨dataPtr, List.mem_append_right _ List.mem_cons_self, rfl⟩, zeroRead,
    size, (pointerAllocation allocated).2.mono (fun _ h => List.mem_append_left _ h), offBound⟩ ?_
  have flagLocated : EntryAction.allocate "%byte_init" .byteInit .i8 flagCount flags ∈ initBase :=
    List.mem_append_left _ (List.mem_append_left _ flagAlloc)
  refine EntryOrdered.cons ⟨(pointerAllocation flagLocated).1, ⟨flags, (pointerAllocation flagLocated).2⟩,
    entryOffset_of_cache declared flagRead (by omega)⟩ ?_
  refine EntryOrdered.cons ⟨⟨initPtr, List.mem_append_right _ List.mem_cons_self, rfl⟩, zeroRead,
    flags, (pointerAllocation flagLocated).2.mono (fun _ h => List.mem_append_left _ h), flatBound⟩
    (EntryOrdered.nil _ _)

private theorem entryRowInputs {setup : VeIR.Output} {base : List EntryAction} {zero flagCount : Ref} {flags : Nat}
    (r : EntryRegionCode zero) (flagAlloc : EntryAction.allocate "%byte_init" .byteInit .i8 flagCount flags ∈ base)
    (encoding : flags ≤ 2^63) (rowBound : r.flat + r.region.size ≤ flags)
    (declared : ConstantsDeclared setup) (zeroRead : EntryConstant setup zero w8 0)
    (len : setup.constants[(64, r.region.size.toUInt64)]? = some r.len)
    (covers : r.bytes.map Sigma.fst = List.range r.region.size)
    (operands : ∀ byte ∈ r.bytes, EntryGepLiteral setup byte.1 byte.2.dataOffset ∧
      EntryGepLiteral setup (r.flat + byte.1) byte.2.initOffset) : EntryOrdered setup base r.actions := by
  let alloc := EntryAction.allocate s!"%r{r.index}" (.region r.index) .i8 r.len r.region.size
  have size := r.region.size
  have baseLen : r.region.size < 2^64 := by omega
  refine EntryOrdered.cons ⟨baseLen, entryWord_of_cache setup declared len⟩ ?_
  apply EntryOrdered.flatMap
  intro byte member pre
  have offBound : byte.1 < r.region.size := List.mem_range.mp (covers ▸ List.mem_map_of_mem (f := Sigma.fst) member)
  exact entryByteInputs byte.2 r.region.size
    (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
    (List.mem_append_left _ (List.mem_append_left _ flagAlloc)) offBound (by omega) encoding (by omega)
    declared zeroRead (operands byte member).1 (operands byte member).2

private theorem entrySlotsBound {items : List (Nat × Option Ref)} {slots : Nat} {start : Nat}
    (listed : items.map Prod.fst = List.range' start (slots - start)) (limit : slots < 2^63) :
    ∀ item ∈ items, item.1 < 2^63 := by
  intro item member
  have onList : item.1 ∈ List.range' start (slots - start) := listed ▸ List.mem_map_of_mem (f := Prod.fst) member
  obtain ⟨_, high⟩ := List.mem_range'_1.mp onList
  have nonempty : start < slots := by omega
  omega

set_option maxHeartbeats 700000 in
private theorem emittedOrder {layout : MemoryLayout} {slots first cap : Nat} (c : EmittedEntry layout slots first cap)
    (setup : VeIR.Output) (declared : ConstantsDeclared setup) (count : Ref) (operands : EntryOperands c count setup)
    (slotsLimit : slots < 2^63) (capLimit : cap * 3 < 2^63) (layoutLimit : layout.totalSize < 2^63) :
    EntryOrdered setup [] c.actions := by
  let a := EntryAction.allocate "%arena" .arena .i64 c.arenaSize slots
  let l := EntryAction.allocate "%local_init" .localInit .i8 c.arenaSize slots
  let t := EntryAction.allocate "%trace" .trace .i64 c.traceSize (max 1 (cap * 3))
  let b := EntryAction.allocate "%byte_init" .byteInit .i8 c.totalBytes (max 1 layout.totalSize)
  let arenaSlots := c.arenaOffsets.map (fun (i, r) => EntryAction.pointer s!"%slot{i}" "%arena" .arena .i64 i r)
  let localSlots := c.flags.map (fun (i, r) => EntryAction.pointer s!"%slot_init{i}" "%local_init" .localInit .i8 i r)
  let arenaPrefix := [a] ++ arenaSlots
  let localPrefix := arenaPrefix ++ [l] ++ localSlots
  let fixed := localPrefix ++ [t] ++ [b]
  have sz := entryWord_of_cache setup declared operands.arena
  have ar : EntryOrdered setup [] [a] := entryAllocationInputs (by omega) sz
  have arSlots : EntryOrdered setup ([] ++ [a]) arenaSlots :=
    entrySlotInputs (fun i => s!"%slot{i}") "%arena" .arena .i64 c.arenaOffsets slots c.arenaSize declared
      (show a ∈ [] ++ [a] from List.mem_cons_self) operands.slots
      (entrySlotsBound (start := 0) (by simpa only [Nat.sub_zero, ← List.range_eq_range'] using c.arenaRange) slotsLimit)
  have localAlloc : EntryOrdered setup arenaPrefix [l] := entryAllocationInputs (by omega) sz
  have localPtrs : EntryOrdered setup (arenaPrefix ++ [l]) localSlots :=
    entrySlotInputs (fun i => s!"%slot_init{i}") "%local_init" .localInit .i8 c.flags slots c.arenaSize declared
      (show l ∈ arenaPrefix ++ [l] from List.mem_append_right _ List.mem_cons_self) operands.flags
      (entrySlotsBound c.flagRange slotsLimit)
  have traceAlloc : EntryOrdered setup localPrefix [t] :=
    entryAllocationInputs (by omega) (entryWord_of_cache setup declared operands.trace)
  have byteAlloc : EntryOrdered setup (localPrefix ++ [t]) [b] :=
    entryAllocationInputs (by omega) (entryWord_of_cache setup declared operands.bytes)
  have zero := entryConstant_of_cache setup declared w8 0 c.zeroByte operands.zeroByte (by decide)
  have regionOrder : EntryOrdered setup fixed (c.regions.flatMap EntryRegionCode.actions) := by
    apply EntryOrdered.flatMap
    intro row member pre
    have regionBound : row.flat + row.region.size ≤ layout.totalSize := (prefixedRows c).each row member
    exact entryRowInputs row (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
      (by omega) (by omega) declared zero (operands.regions row member).1 (c.byteOrder row member) (operands.regions row member).2
  have fixedOrder := ((((ar.append arSlots).append localAlloc).append localPtrs).append traceAlloc).append byteAlloc
  simpa only [fixed, localPrefix, arenaPrefix, arenaSlots, localSlots, a, l, t, b, EmittedEntry.actions,
    List.append_assoc, List.singleton_append] using fixedOrder.append regionOrder

/-! ## Assembly, definition uniqueness and the header certificate -/

private def entryBuffer (a : EntryAction) : Option Buffer := a.allocates.map Prod.fst

private theorem byteBuffers {zero : Ref} {i flat off : Nat} (code : EntryRegionByteCode i flat off zero) :
    code.actions.filterMap entryBuffer = [] := rfl

private theorem rowBuffers {zero : Ref} (r : EntryRegionCode zero) :
    r.actions.filterMap entryBuffer = [.region r.index] := by
  unfold EntryRegionCode.actions
  simp only [List.filterMap_cons, List.filterMap_flatMap, byteBuffers]
  rw [show (r.bytes.flatMap (fun _ => [] : _ → List Buffer)) = [] from List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)]
  rfl

private theorem regionBuffers {zero : Ref} {i flat : Nat} {rs : List MemRegion} {cs : List (EntryRegionCode zero)}
    (rows : EntryRows zero i flat rs cs) :
    (cs.flatMap EntryRegionCode.actions).filterMap entryBuffer = (List.range' i rs.length).map Buffer.region := by
  induction rows with
  | nil => rfl
  | cons _ _ _ ih =>
    rw [List.flatMap_cons, List.filterMap_append, rowBuffers, ih]
    simp [List.range'_succ]

private theorem entrySlotBuffers (xs : List (Nat × Option Ref)) (name : Nat → String) (root : String)
    (buf : Buffer) (elem : Element) :
    (xs.map (fun (i, r) => EntryAction.pointer (name i) root buf elem i r)).filterMap entryBuffer = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x; exact ih

private theorem emittedBuffersNodup {layout : MemoryLayout} {slots first cap : Nat} (c : EmittedEntry layout slots first cap) :
    (c.actions.filterMap entryBuffer).Nodup := by
  have regions := regionBuffers (prefixedRows c)
  rw [EmittedEntry.actions]
  simp only [List.filterMap_append, regions]
  rw [entrySlotBuffers c.arenaOffsets (fun i => s!"%slot{i}") "%arena" .arena .i64,
    entrySlotBuffers c.flags (fun i => s!"%slot_init{i}") "%local_init" .localInit .i8]
  change ([Buffer.arena, .localInit, .trace, .byteInit] ++ (List.range' 0 layout.regions.length).map Buffer.region).Nodup
  apply List.nodup_append.mpr
  refine ⟨by decide, ?_, ?_⟩
  · apply List.nodup_iff_pairwise_ne.mpr
    rw [List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.mp List.nodup_range').imp (fun h eq => h (Buffer.region.inj eq))
  · intro a front b back eq
    obtain ⟨i, _, same⟩ := List.mem_map.mp back
    subst b a
    simp at front

private theorem flatInstructionDefinitions (xs : List Instruction) :
    xs.flatMap instructionDefinitions = xs.filterMap (fun | .bind name _ => some name | .store .. => none) := by
  induction xs with
  | nil => rfl
  | cons head tail ih => cases head <;> simp [instructionDefinitions, ih]

private theorem entryDefines {a : EntryAction} {name : String} {ptr : Pointer}
    (h : a.defines = some (name, ptr)) : name ∈ instructionDefinitions a.instruction := by
  cases a with
  | allocate n b e r s =>
    have eq := (Prod.mk.inj (Option.some.inj h)).1
    simp [EntryAction.instruction, instructionDefinitions, eq]
  | pointer n base buf elem idx off =>
    have eq := (Prod.mk.inj (Option.some.inj h)).1
    cases off <;> simp [EntryAction.instruction, instructionDefinitions, eq]
  | zeroByte => cases h

private theorem entryNoNameCollision {setup : VeIR.Output} {pre : List EntryAction} {act : EntryAction}
    {rest : List EntryAction} {name : String} (defn : name ∈ instructionDefinitions act.instruction)
    (nodup : (setup.constantDecls.toList.flatMap instructionDefinitions ++
      ((pre ++ act :: rest).map EntryAction.instruction).flatMap instructionDefinitions).Nodup) :
    (∀ w v, Instruction.bind name (.const w v) ∈ setup.constantDecls.toList → False) ∧
      ∀ prior ∈ pre, ∀ p, prior.defines ≠ some (name, p) := by
  have split := List.nodup_append.mp nodup
  have actIn : name ∈ ((pre ++ act :: rest).map EntryAction.instruction).flatMap instructionDefinitions := by
    exact List.mem_flatMap.mpr ⟨act.instruction, List.mem_map_of_mem (List.mem_append_right _ List.mem_cons_self), defn⟩
  refine ⟨fun w v h => split.2.2 name (List.mem_flatMap.mpr ⟨_, h, by simp [instructionDefinitions]⟩) _ actIn rfl, ?_⟩
  have before := split.2.1
  simp only [List.map_append, List.flatMap_append, List.map_cons, List.flatMap_cons] at before
  intro prior hp ptr claim
  exact (List.nodup_append.mp before).2.2 name
    (List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem hp, entryDefines claim⟩) name (List.mem_append_left _ defn) rfl

private theorem entryOrder_ready {setup : VeIR.Output} {actions : List EntryAction}
    (ordered : EntryOrdered setup [] actions)
    (names : (setup.constantDecls.toList.flatMap instructionDefinitions ++
      (actions.map EntryAction.instruction).flatMap instructionDefinitions).Nodup)
    (buffers : (actions.filterMap entryBuffer).Nodup) :
    ∀ pre act rest, actions = pre ++ act :: rest → act.ready setup pre := by
  intro pre act rest split
  subst actions
  have input := ordered pre act rest rfl
  simp only [List.nil_append] at input
  cases act with
  | allocate n b e r size =>
    have fresh := entryNoNameCollision (name := n) (by simp [EntryAction.instruction, instructionDefinitions]) names
    refine ⟨fresh, input.1, input.2, ?_⟩
    intro prior hp elem len claim
    simp only [List.filterMap_append, List.filterMap_cons, entryBuffer, EntryAction.allocates, Option.map_some] at buffers
    have earlier : b ∈ pre.filterMap entryBuffer := List.mem_filterMap.mpr ⟨prior, hp, by
      unfold entryBuffer
      rw [claim]
      rfl⟩
    exact (List.nodup_append.mp buffers).2.2 b earlier b List.mem_cons_self rfl
  | pointer n base buf e off index =>
    have named : n ∈ instructionDefinitions (EntryAction.pointer n base buf e off index).instruction := by
      cases index <;> exact List.mem_cons_self
    have fresh := entryNoNameCollision named names
    exact ⟨fresh, input.1, input.2.1, input.2.2⟩
  | zeroByte => exact input

private theorem definitionsNodup_at {blocks : List VeIRCore.Block} {b : VeIRCore.Block}
    (h : (blocks.flatMap VeIRCore.Block.definitions).Nodup) (mem : b ∈ blocks) : b.definitions.Nodup :=
  (List.pairwise_flatMap.mp (List.nodup_iff_pairwise_ne.mp h)).1 b mem

private theorem clearWrites (c : ClearCode) (n : String) (h : n ∈ c.writes) :
    n ∈ c.guard.definitions ∨ n ∈ c.body.definitions := by
  simp only [ClearCode.writes, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> simp [ClearCode.guard, ClearCode.body, VeIRCore.Block.definitions, VeIR.intRef]

private theorem clearNamesFresh_from_nodup {c : ClearCode} (guard : c.guard.definitions.Nodup)
    (ptrAway : c.ptrName ∉ c.guard.definitions) : c.testName ≠ "%clearIndex" ∧ c.ptrName ≠ "%clearIndex" := by
  constructor
  · change ["%clearIndex", c.testName].Nodup at guard
    exact Ne.symm ((List.nodup_cons.mp guard).1 ∘ (fun h => List.mem_singleton.mpr h))
  · intro eq
    exact ptrAway (by simp [ClearCode.guard, VeIRCore.Block.definitions, VeIR.intRef, eq])

private theorem headerModuleBlock {setup body : VeIR.Output} {m : VeIRModule} {arity i : Nat}
    {b : VeIRCore.Block} (found : setup.blocks[i]? = some (draftOf b)) (pos : 0 < i)
    (finish : VeIR.finishModule setup body arity = .ok m) : m.blocks[i]? = some b := by
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  have source : (setup.blocks ++ body.blocks)[i]? = some (draftOf b) :=
    (Array.getElem?_append_left inside).trans found
  have result := veir_finishModule_block setup body m arity i _ b.term finish source rfl
  cases b
  simpa only [draftOf, beq_iff_eq, Nat.ne_of_gt pos, ite_false] using result

private theorem headerMapBlock {m : VeIRModule} {blocks : Blocks} (map : buildBlockMap m.blocks = .ok blocks)
    {i : Nat} {b : VeIRCore.Block} (h : m.blocks[i]? = some b) : blocks[b.label]? = some b :=
  (veir_buildBlockMap_sound _ _ map).2.1 b (List.mem_of_getElem? (Array.getElem?_toList.trans h))

private theorem headerEntryDefinitions (setup : VeIR.Output) (acts : List EntryAction) (slots : Nat) (zero : Ref)
    (entry : VeIRCore.Block) (args : entry.args = [])
    (code : entry.body.toList = setup.constantDecls.toList ++ acts.map EntryAction.instruction ++ entryWordStoresBody slots zero) :
    entry.definitions = setup.constantDecls.toList.flatMap instructionDefinitions ++
      (acts.map EntryAction.instruction).flatMap instructionDefinitions := by
  have noDefs : (entryWordStoresBody slots zero).flatMap instructionDefinitions = [] := by
    unfold entryWordStoresBody
    generalize List.range slots = indices
    induction indices with
    | nil => rfl
    | cons x xs ih => exact ih
  unfold VeIRCore.Block.definitions
  rw [args, List.map_nil, List.nil_append]
  calc
    _ = entry.body.toList.flatMap instructionDefinitions := (flatInstructionDefinitions _).symm
    _ = _ := by simp only [code, List.flatMap_append, noDefs, List.append_nil]

set_option maxHeartbeats 900000 in
private theorem headerCode_of_parts (p : Program) (layout : MemoryLayout) (calls : List Invocation) (cap : Nat)
    (m : VeIRModule) (blocks : Blocks) (refs : List Ref) (body setup : VeIR.Output)
    (bodyLimit : body.nextSlot < 2^60) (total : layout.totalSize < 2^63) (capacity : cap * 3 < 2^60)
    (runtime : (VeIR.runtime p layout calls cap).run
        {firstLocalSlot := VeIR.firstReturnSlot + calls.length, nextSlot := VeIR.firstReturnSlot + calls.length} = .ok (refs, body))
    (header : (VeIR.header layout body.nextSlot cap (if calls.isEmpty then "finish" else "invoke0")).run
        {body with blocks := #[], localValues := {}} = .ok ((), setup))
    (finish : VeIR.finishModule setup body refs.length = .ok m) (map : buildBlockMap m.blocks = .ok blocks)
    (lowered : VeIR.lower p layout calls cap = .ok m) :
    ∃ entry clear, m.blocks[0]? = some entry ∧ blocks["entry"]? = some entry ∧
      entry.label = "entry" ∧ entry.args = [] ∧
      blocks["clear"]? = some clear.guard ∧ blocks["clearStep"]? = some clear.body ∧
      clear.start = (if calls.isEmpty then "finish" else "invoke0") ∧
      RuntimeHeaderCode setup layout body.nextSlot (VeIR.firstReturnSlot + calls.length) cap entry clear := by
  let first := VeIR.firstReturnSlot + calls.length
  let input : VeIR.Output := {body with blocks := #[], localValues := {}}
  let start := if calls.isEmpty then "finish" else "invoke0"
  have original : (VeIR.header layout body.nextSlot cap start).run input = .ok ((), setup) := header
  rw [entryHeader_split, StateT.run_bind] at original
  obtain ⟨⟨⟨zero, count⟩, cut⟩, alloc, tail⟩ := veir_except_bind_ok original
  obtain ⟨emitted, zeroEq, operands, draftAt⟩ := entryAllocations_emitted layout body.nextSlot cap input cut zero count alloc
  obtain ⟨clear, target, zeroRef, countRef, guard, loop, one, cache, kept⟩ := clearTail_blocks zero count start cut setup tail
  have after : EntryOperands emitted count setup := operands.keep cache
  let effects := veir_runtime_builder_extends p layout calls cap _ body refs runtime
  have firstSlot : body.firstLocalSlot = first := effects.firstLocalSlot
  have fromHeader := veir_header_builder_extends layout body.nextSlot cap _ input setup header
  have forms : RuntimeConstantForms setup := fromHeader.forms (effects.forms (by intro _ h; simp at h))
  have decl : ConstantsDeclared setup := fromHeader.declared (effects.declared veir_empty_constants_declared)
  let xs := emitted.actions.map EntryAction.instruction ++ entryWordStoresBody body.nextSlot zero
  let draft : VeIR.DraftBlock := ⟨"entry", [], xs.toArray, some (.br ⟨"clear", [zero]⟩)⟩
  let entry : VeIRCore.Block := ⟨"entry", [], setup.constantDecls ++ xs.toArray, .br ⟨"clear", [zero]⟩⟩
  have atCut : cut.blocks[0]? = some draft := draftAt
  have positive : 0 < cut.blocks.size := (Array.getElem?_eq_some_iff.mp atCut).1
  have atSetup : setup.blocks[0]? = some draft := (kept 0 positive).trans atCut
  have inAssembly : (setup.blocks ++ body.blocks)[0]? = some draft :=
    (Array.getElem?_append_left (Array.getElem?_eq_some_iff.mp atSetup).1).trans atSetup
  have inModule : m.blocks[0]? = some entry := by
    simpa only [entry, draft, beq_self_eq_true, ite_true] using
      veir_finishModule_block setup body m refs.length 0 draft _ finish inAssembly rfl
  have guardIn := headerModuleBlock guard positive finish
  have bodyIn := headerModuleBlock loop (Nat.zero_lt_succ _) finish
  have guardAt : blocks["clear"]? = some clear.guard := headerMapBlock map guardIn
  have bodyAt : blocks["clearStep"]? = some clear.body := headerMapBlock map bodyIn
  have ⟨_, _, _, unique, _⟩ := veir_finishModule_namespace setup body _ m finish
  have entryNames := definitionsNodup_at unique (List.mem_of_getElem? (Array.getElem?_toList.trans inModule))
  have guardNames := definitionsNodup_at unique (List.mem_of_getElem? (Array.getElem?_toList.trans guardIn))
  have protects (name : String) (h : name ∈ entry.definitions) : name ∉ clear.writes := by
    intro w
    rcases clearWrites clear name w with inGuard | inLoop
    · exact veir_namespace_disjoint p layout calls cap m lowered 0 cut.blocks.size entry clear.guard
        inModule guardIn (by omega) name h inGuard
    · exact veir_namespace_disjoint p layout calls cap m lowered 0 (cut.blocks.size + 1) entry clear.body
        inModule bodyIn (by omega) name h inLoop
  have ptrAway : clear.ptrName ∉ clear.guard.definitions := by
    apply veir_namespace_disjoint p layout calls cap m lowered (cut.blocks.size + 1) cut.blocks.size _ _
      bodyIn guardIn (by omega)
    simp [ClearCode.body, VeIRCore.Block.definitions]
  have format : entry.body.toList = setup.constantDecls.toList ++ emitted.actions.map EntryAction.instruction ++
      entryWordStoresBody body.nextSlot zero := by simp [entry, xs, List.append_assoc]
  have definitions := headerEntryDefinitions setup emitted.actions body.nextSlot zero entry rfl format
  rw [definitions] at entryNames
  have constantStable (name w v) (h : Instruction.bind name (.const w v) ∈ setup.constantDecls.toList) :
      name ∉ clear.writes := protects name (by
    rw [definitions]
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, h, by simp [instructionDefinitions]⟩))
  have actionStable (a : EntryAction) (h : a ∈ emitted.actions) (n : String) (ptr : Pointer)
      (made : a.defines = some (n, ptr)) : n ∉ clear.writes := protects n (by
    rw [definitions]
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨a.instruction, List.mem_map_of_mem h, entryDefines made⟩))
  have zeroRead : EntryConstant setup clear.zero w64 0 :=
    zeroRef.symm ▸ zeroEq ▸ entryWord_of_cache setup decl after.zeroWord
  have oneRead : EntryConstant setup clear.one w64 1 := entryWord_of_cache setup decl one
  have countRead : EntryConstant setup clear.size w64 (cap * 3).toUInt64 :=
    countRef.symm ▸ entryWord_of_cache setup decl after.traceCount
  have constApart (r : Ref) (w : Width) (x : UInt64) (h : EntryConstant setup r w x) : r.name ∉ clear.writes := by
    obtain ⟨_, raw, used, _⟩ := h
    exact constantStable _ _ _ used
  have traceApart : "%trace" ∉ clear.writes := by
    obtain ⟨a, mem, named⟩ := (emittedPlan emitted).tracePtr
    exact actionStable a mem _ _ named
  have static : RuntimeHeaderCode setup layout body.nextSlot body.firstLocalSlot cap entry clear := by
    refine ⟨?_, (List.nodup_append.mp entryNames).1, ?_, constantStable, zeroRead, oneRead, countRead, ?_,
      (clearNamesFresh_from_nodup guardNames ptrAway).1, (clearNamesFresh_from_nodup guardNames ptrAway).2, ?_⟩
    · intro i h
      obtain ⟨suffix, w, v, hf⟩ := forms i h
      exact ⟨_, w, v, hf⟩
    · refine ⟨emitted.actions, ?_, entryOrder_ready (emittedOrder emitted setup decl count after (by omega) (by omega) total)
        entryNames (emittedBuffersNodup emitted), emittedPlan emitted, actionStable⟩
      simpa only [entryWordStoresBody, zeroRef] using format
    · simp only [entry, zeroRef]
    · intro n belongs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at belongs
      rcases belongs with rfl | rfl | rfl | rfl
      · exact constApart _ _ _ countRead
      · exact constApart _ _ _ zeroRead
      · exact constApart _ _ _ oneRead
      · exact traceApart
  refine ⟨entry, clear, inModule, headerMapBlock map inModule, rfl, rfl, guardAt, bodyAt, target, ?_⟩
  change RuntimeHeaderCode setup layout body.nextSlot first cap entry clear
  rw [← firstSlot]
  exact static

/-! ## The initial invocation block -/

/-- Activation expansion may revisit a cursor to finish a caller's code.
    It still preserves the label and argument list at every existing index. -/
private def KeepsBlockShape (s t : VeIR.Output) : Prop :=
  ∀ (i : Nat) (b : VeIR.DraftBlock), s.blocks[i]? = some b →
    ∃ c : VeIR.DraftBlock, t.blocks[i]? = some c ∧ c.label = b.label ∧ c.args = b.args

private theorem KeepsBlockShape.refl (s : VeIR.Output) : KeepsBlockShape s s :=
  fun _ b h => ⟨b, h, rfl, rfl⟩

private theorem KeepsBlockShape.trans {s t u : VeIR.Output} (first : KeepsBlockShape s t)
    (last : KeepsBlockShape t u) : KeepsBlockShape s u := by
  intro i b h
  obtain ⟨c, hc, label, args⟩ := first i b h
  obtain ⟨d, hd, nextLabel, nextArgs⟩ := last i c hc
  exact ⟨d, hd, nextLabel.trans label, nextArgs.trans args⟩

private theorem KeepsBlockShape.of_eq {s t : VeIR.Output} (h : t.blocks = s.blocks) : KeepsBlockShape s t :=
  fun _ b atBlock => ⟨b, h.symm ▸ atBlock, rfl, rfl⟩

private theorem KeepsBlockShape.of_extends {s t : VeIR.Output} (h : OutputExtends s t) : KeepsBlockShape s t := by
  intro i b found
  obtain ⟨c, atNext, ext⟩ := h.blocks i b found
  exact ⟨c, atNext, ext.label, ext.args⟩

private theorem KeepsBlockShape.modified (s : VeIR.Output) (j : Nat) (f : VeIR.DraftBlock → VeIR.DraftBlock)
    (label : ∀ x, (f x).label = x.label) (args : ∀ x, (f x).args = x.args) :
    KeepsBlockShape s {s with blocks := s.blocks.modify j f} := by
  intro i b found
  by_cases eq : j = i
  · refine ⟨f b, ?_, label _, args _⟩
    simp only [Array.getElem?_modify, eq, ite_true, found, Option.map_some]
  · exact ⟨b, by simp only [Array.getElem?_modify, eq, ite_false, found], rfl, rfl⟩

private def ShapeEffect {α : Type} (action : VeIR.Emit α) : Prop :=
  ∀ s x t, action.run s = .ok (x, t) → KeepsBlockShape s t

private theorem shapeBind {α β : Type} {a : VeIR.Emit α} {b : α → VeIR.Emit β}
    (h : ShapeEffect a) (k : ∀ x, ShapeEffect (b x)) : ShapeEffect (a >>= b) := by
  intro s x t run
  rw [StateT.run_bind] at run
  obtain ⟨⟨y, mid⟩, first, last⟩ := veir_except_bind_ok run
  exact (h _ _ _ first).trans (k y _ _ _ last)

private theorem shapePure {α : Type} (x : α) : ShapeEffect (pure x) := by
  intro s _ _ run
  cases Except.ok.inj run
  exact KeepsBlockShape.refl s

private theorem shapeGet : ShapeEffect (get : VeIR.Emit VeIR.Output) := by
  intro s _ _ run
  cases Except.ok.inj run
  exact KeepsBlockShape.refl s

private theorem shapeLift {α : Type} (action : Except String α) : ShapeEffect (liftM action) := by
  intro s _ _ run
  cases action with
  | error => cases run
  | ok => cases Except.ok.inj run; exact .refl s

private theorem shapeModify (f : VeIR.Output → VeIR.Output) (h : ∀ s, KeepsBlockShape s (f s)) :
    ShapeEffect (modify f) := by
  intro s _ _ run
  cases Except.ok.inj run
  exact h _

private theorem shapeForIn {α β : Type} (items : List α) (acc : β) (body : α → β → VeIR.Emit (ForInStep β))
    (h : ∀ a ∈ items, ∀ b, ShapeEffect (body a b)) : ShapeEffect (forIn items acc body) := by
  induction items generalizing acc with
  | nil => exact shapePure _
  | cons first rest ih =>
    rw [List.forIn_cons]
    refine shapeBind (h first List.mem_cons_self acc) fun result => ?_
    cases result with
    | done => exact shapePure _
    | yield a => exact ih a (fun item member => h item (List.mem_cons_of_mem _ member))

private theorem shapeRange {β : Type} (range : Std.Legacy.Range) (acc : β)
    (body : Nat → β → VeIR.Emit (ForInStep β)) (h : ∀ i b, ShapeEffect (body i b)) :
    ShapeEffect (forIn range acc body) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact shapeForIn _ _ _ (fun i _ => h i)

private theorem shapeArray {α β : Type} (items : Array α) (acc : β)
    (body : α → β → VeIR.Emit (ForInStep β)) (h : ∀ i b, ShapeEffect (body i b)) :
    ShapeEffect (forIn items acc body) := by
  rw [← Array.forIn_toList]
  exact shapeForIn _ _ _ (fun i _ => h i)

private theorem shapeMap {α β : Type} (items : List α) (f : α → VeIR.Emit β)
    (h : ∀ x, ShapeEffect (f x)) : ShapeEffect (items.mapM f) := by
  induction items with
  | nil => exact shapePure _
  | cons head tail ih =>
    rw [List.mapM_cons]
    exact shapeBind (h head) fun _ => shapeBind ih fun _ => shapePure _

private theorem shapeFresh (tag : String) : ShapeEffect (VeIR.fresh tag) := by
  intro s _ _ run
  cases Except.ok.inj run
  exact KeepsBlockShape.refl s

private theorem shapeBegin (label : String) (args : List Ref) : ShapeEffect (VeIR.begin label args) := by
  intro s _ _ run
  cases Except.ok.inj run
  intro i b found
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  exact ⟨b, by rw [Array.getElem?_push_lt inside, ← Array.getElem?_eq_getElem inside]; exact found, rfl, rfl⟩

private theorem shapeInst (op : Op) : ShapeEffect (VeIR.inst op) := by
  intro s _ _ run
  rw [veir_inst] at run
  cases Except.ok.inj run
  exact KeepsBlockShape.modified s _ _ (fun _ => rfl) (fun _ => rfl)

private theorem shapeAdd (instr : Instruction) : ShapeEffect (VeIR.addInstruction instr) :=
  shapeModify _ fun s => KeepsBlockShape.modified s _ _ (fun _ => rfl) (fun _ => rfl)

private theorem shapeTerminate (term : Terminator) : ShapeEffect (VeIR.terminate term) :=
  shapeModify _ fun s => KeepsBlockShape.modified s _ _ (fun _ => rfl) (fun _ => rfl)

private theorem shapeReserve (size : Nat) : ShapeEffect (VeIR.reserveLocals size) := by
  intro s _ _ run
  cases Except.ok.inj run
  exact KeepsBlockShape.refl s

private theorem shapeConstant (n : UInt64) (bits : Nat) : ShapeEffect (VeIR.constant n bits) := by
  intro s r t run
  exact KeepsBlockShape.of_eq (veir_constant_blocks s t n bits r run).1

private theorem shapeWriteLocal (slot : Nat) (ref : Ref) : ShapeEffect (VeIR.writeLocal slot ref) := by
  unfold VeIR.writeLocal VeIR.store
  refine shapeBind (shapeAdd _) fun _ => shapeBind shapeGet fun _ => ?_
  split
  · exact shapeBind (shapeConstant _ _) fun _ => shapeBind (shapeAdd _) fun _ => shapeModify _ fun _ => KeepsBlockShape.of_eq rfl
  · exact shapeModify _ fun _ => KeepsBlockShape.of_eq rfl

private theorem shapeBin (op : BinOp) (a b : Ref) (w : Nat) : ShapeEffect (VeIR.bin op a b w) :=
  shapeBind (shapeLift _) fun _ => shapeInst _

private theorem shapeCmp (op : Pred) (a b : Ref) (w : Nat) : ShapeEffect (VeIR.cmp op a b w) :=
  shapeBind (shapeLift _) fun _ => shapeInst _

private theorem shapeSelect (c a b : Ref) (w : Nat) : ShapeEffect (VeIR.select c a b w) :=
  shapeBind (shapeLift _) fun _ => shapeInst _

private theorem shapeConvert (r : Ref) (src dst : Nat) (signed : Bool) : ShapeEffect (VeIR.convert r src dst signed) := by
  unfold VeIR.convert
  split
  · exact shapePure _
  · exact shapeBind (shapeLift _) fun _ => shapeBind (shapeLift _) fun _ => shapeInst _

private theorem shapeInitialized (ref : Ref) : ShapeEffect (VeIR.requireInitialized ref) := by
  unfold VeIR.requireInitialized
  exact shapeBind (shapeInst _) fun _ => shapeBind (shapeConstant _ _) fun _ =>
    shapeBind (shapeCmp _ _ _ _) fun _ => shapeBind (shapeFresh _) fun _ =>
    shapeBind (shapeTerminate _) fun _ => shapeBegin _ _

private theorem shapeReadLocal (slot : Nat) : ShapeEffect (VeIR.readLocal slot) := by
  unfold VeIR.readLocal
  refine shapeBind shapeGet fun _ => ?_
  split
  · exact shapePure _
  · refine shapeBind shapeGet fun _ => ?_
    have tail : ShapeEffect (do
        let value ← VeIR.load (VeIR.ptrRef s!"%slot{slot}")
        modify fun s => {s with localValues := s.localValues.insert slot value}
        return value) :=
      shapeBind (shapeInst _) fun _ => shapeBind (shapeModify _ fun _ => KeepsBlockShape.of_eq rfl) fun _ => shapePure _
    split
    · exact shapeBind shapeGet fun _ => shapeBind (shapeInitialized _) fun _ =>
        shapeBind (shapeModify _ fun _ => KeepsBlockShape.of_eq rfl) fun _ => tail
    · exact tail

private theorem shapeGepOp (base : Ref) (elem : Element) (i : Nat) : ShapeEffect (VeIR.gepOp base elem i) := by
  unfold VeIR.gepOp
  split
  · exact shapePure _
  · exact shapeBind (shapeConstant _ _) fun _ => shapePure _

private theorem shapeThrow {α : Type} (err : String) : ShapeEffect (throw err : VeIR.Emit α) := by
  intro _ _ _ ran
  cases ran

-- Run the compositional proof on the visible monadic spine. Recursive
-- lowering and mutations that allocate locals use explicit lemmas above.
private theorem shapeLit (n : Nat) : ShapeEffect (VeIR.lit n) := shapeConstant _ _
private theorem shapeBranch (label : String) (args : List Ref) : ShapeEffect (VeIR.branch label args) := shapeTerminate _
private theorem shapeCond (ref : Ref) (yes no : String) : ShapeEffect (VeIR.condBranch ref yes no) := shapeTerminate _
private theorem shapeLoad (ptr : Ref) (elem : Element) : ShapeEffect (VeIR.load ptr elem) := shapeInst _
private theorem shapeStoreWord (word ptr : Ref) (elem : Element) : ShapeEffect (VeIR.store word ptr elem) := shapeAdd _
private theorem shapeGepDyn (ptr : Ref) (elem : Element) (offset : Ref) : ShapeEffect (VeIR.gepDyn ptr elem offset) := shapeInst _

local macro "shape_core" : tactic => `(tactic|
  first
  | assumption
  | apply shapeForIn
  | apply shapeRange
  | apply shapeArray
  | apply shapeMap
  | apply shapePure
  | apply shapeGet
  | apply shapeLift
  | apply shapeConstant
  | apply shapeBegin
  | apply shapeFresh
  | apply shapeInst
  | apply shapeAdd
  | apply shapeTerminate
  | apply shapeReserve
  | apply shapeWriteLocal
  | apply shapeReadLocal
  | apply shapeBin
  | apply shapeCmp
  | apply shapeSelect
  | apply shapeConvert
  | apply shapeGepOp
  | apply shapeInitialized
  | apply shapeThrow
  | apply shapeLit
  | apply shapeBranch
  | apply shapeCond
  | apply shapeLoad
  | apply shapeStoreWord
  | apply shapeGepDyn
  | exact shapeModify _ (fun _ => KeepsBlockShape.of_eq rfl)
  | apply shapeBind)

local macro "shape_step" : tactic => `(tactic| first | with_reducible shape_core | with_reducible intro _ | split | dsimp only)

private theorem shapeEmitShift (op : BinOp) (w rw : Nat) (a b : Ref) : ShapeEffect (VeIR.emitShift op w rw a b) := by
  unfold VeIR.emitShift
  repeat' shape_step

private theorem shapeExpression (base : Nat) (e : Expr) : ShapeEffect (VeIR.expression base e) := by
  induction e <;> rw [VeIR.expression] <;> repeat' first | with_reducible apply shapeEmitShift | shape_step

private theorem shapeWord (base : Nat) (e : Expr) : ShapeEffect (VeIR.word base e) :=
  shapeBind (shapeExpression _ _) fun _ => shapeConvert _ _ _ _

private theorem shapeCondition (base : Nat) (e : Expr) : ShapeEffect (VeIR.condition base e) := by
  unfold VeIR.condition
  repeat' first | with_reducible apply shapeExpression | shape_step

private theorem shapeMemory (dst : Option Nat) (width : Nat) (endian : Endian) (address data : Ref) :
    ShapeEffect (VeIR.emitMemory dst width endian address data) := by
  unfold VeIR.emitMemory
  refine shapeBind (shapeFresh _) fun join => ?_
  intro s r t run
  rw [StateT.run_bind, StateT.run_get] at run
  simp only [pure_bind] at run
  rw [StateT.run_bind, StateT.run_set] at run
  simp only [pure_bind] at run
  let mid : VeIR.Output := {s with resumes := s.resumes.push join}
  have rest : ShapeEffect (do
      let w ← VeIR.lit width
      let le ← VeIR.lit (if endian == .little then 1 else 0)
      let op ← VeIR.lit (if dst.isSome then 0 else 1)
      let resume ← VeIR.lit s.resumes.size
      VeIR.branch "access" [address, data, w, le, op, resume]
      VeIR.begin join
      if let some slot := dst then VeIR.writeLocal slot (← VeIR.readLocal VeIR.memoryResultSlot)) := by
    repeat' shape_step
  exact rest mid r t run

private theorem shapeStore (base width : Nat) (endian : Endian) (address data : Expr) :
    ShapeEffect (VeIR.emitStore base width endian address data) := by
  unfold VeIR.emitStore
  repeat' first | with_reducible apply shapeWord | with_reducible apply shapeMemory | shape_step

private theorem shapeEdge (site : String) (fn : Function) (base prev target : Nat) :
    ShapeEffect (VeIR.edge site fn base prev target) := by
  unfold VeIR.edge
  repeat' shape_step

private theorem shapeEnter (activation : VeIR.Instance) (args : List Ref) : ShapeEffect (VeIR.enter activation args) := by
  unfold VeIR.enter
  repeat' shape_step

set_option maxHeartbeats 1000000 in
private theorem shapeActivation (p : Program) (fuel id result : Nat) (ret : String) (ancestors : List Nat) :
    ShapeEffect (VeIR.lowerActivation p id result ret ancestors fuel) := by
  induction fuel generalizing id result ret ancestors with
  | zero => exact shapeThrow _
  | succ fuel ih =>
    rw [VeIR.lowerActivation]
    repeat' first | with_reducible apply ih | with_reducible apply shapeWord | with_reducible apply shapeCondition | with_reducible apply shapeMemory |
      apply shapeStore | with_reducible apply shapeEdge | with_reducible apply shapeEnter | shape_step


private theorem shapeRun {α : Type} {act : VeIR.Emit α} {s t : VeIR.Output} {x : α}
    (run : act.run s = .ok (x, t)) (effect : ShapeEffect act) : KeepsBlockShape s t := effect _ _ _ run

private theorem shapeMemoryRuntime (layout : MemoryLayout) (capacity : Nat) : ShapeEffect (VeIR.memoryRuntime layout capacity) :=
  fun _ _ _ run => KeepsBlockShape.of_extends ((veir_memoryRuntime_mono layout capacity) _ _ _ trivial run).1

private theorem shapeResultWire (layout : MemoryLayout) (calls capacity : Nat) : ShapeEffect (VeIR.resultWire layout calls capacity) := by
  unfold VeIR.resultWire VeIR.gep
  repeat' shape_step

private theorem shapeInvocation (p : Program) (calls : Nat) (item : Invocation × Nat) (acc : PUnit) :
    ShapeEffect (do
      let (inv, i) := item
      let after := if i + 1 < calls then s!"invoke{i + 1}" else "finish"
      let activation ← VeIR.lowerFunction p inv.target (VeIR.firstReturnSlot + i) after
      VeIR.begin s!"invoke{i}"
      VeIR.writeLocal VeIR.invocationSlot (← VeIR.lit i)
      VeIR.enter activation (← inv.args.mapM (VeIR.constant ·))
      return (ForInStep.yield acc)) := by
  rcases item with ⟨inv, i⟩
  unfold VeIR.lowerFunction
  repeat' first | with_reducible apply shapeActivation | with_reducible apply shapeEnter | shape_step

private theorem invokeZeroDraft (p : Program) (layout : MemoryLayout) (head : Invocation) (calls : List Invocation) (cap : Nat)
    (initial body : VeIR.Output) (result : List Ref)
    (runtime : (VeIR.runtime p layout (head :: calls) cap).run initial = .ok (result, body)) :
    ∃ (i : Nat) (b : VeIR.DraftBlock), body.blocks[i]? = some b ∧ b.label = "invoke0" ∧ b.args = [] := by
  unfold VeIR.runtime at runtime
  rw [StateT.run_bind] at runtime
  obtain ⟨⟨_, beforeTrap⟩, invokes, epilogue⟩ := veir_except_bind_ok runtime
  have tail : KeepsBlockShape beforeTrap body := shapeRun epilogue (by
    repeat' first | with_reducible apply shapeMemoryRuntime | with_reducible apply shapeResultWire | shape_step)
  rw [List.zipIdx_cons, List.forIn_cons, StateT.run_bind] at invokes
  obtain ⟨⟨stepResult, afterFirst⟩, invoke, rest⟩ := veir_except_bind_ok invokes
  rw [StateT.run_bind] at invoke
  obtain ⟨⟨_, activated⟩, _, opened⟩ := veir_except_bind_ok invoke
  rw [StateT.run_bind] at opened
  obtain ⟨⟨_, began⟩, start, emitted⟩ := veir_except_bind_ok opened
  have first : began.blocks[activated.blocks.size]? = some ⟨"invoke0", [], #[], none⟩ := by
    cases Except.ok.inj start
    have label : s!"invoke{(0 : Nat)}" = "invoke0" := by
      change "invoke" ++ Nat.repr 0 = "invoke0"
      rw [Nat.repr_of_lt (by decide : 0 < 10), Nat.digitChar_eq_zero.mpr rfl]
      decide
    simpa only [label] using Array.getElem?_push_size (xs := activated.blocks)
      (x := (⟨s!"invoke{(0 : Nat)}", [], #[], none⟩ : VeIR.DraftBlock))
  have firstTail := shapeRun emitted (by repeat' first | with_reducible apply shapeEnter | shape_step)
  have more : KeepsBlockShape afterFirst beforeTrap := shapeRun rest (by
    cases stepResult with
    | done => exact shapePure _
    | yield u =>
      apply shapeForIn
      intro item _ acc
      exact shapeInvocation p (head :: calls).length item acc)
  obtain ⟨finish, atFinish, label, args⟩ := (firstTail.trans (more.trans tail)) _ _ first
  exact ⟨_, finish, atFinish, label, args⟩

private theorem headerStart_of_parts (p : Program) (layout : MemoryLayout) (calls : List Invocation) (cap : Nat)
    (m : VeIRModule) (blocks : Blocks) (refs : List Ref) (body setup : VeIR.Output)
    (runtime : (VeIR.runtime p layout calls cap).run
      {firstLocalSlot := VeIR.firstReturnSlot + calls.length, nextSlot := VeIR.firstReturnSlot + calls.length} = .ok (refs, body))
    (header : (VeIR.header layout body.nextSlot cap (if calls.isEmpty then "finish" else "invoke0")).run
      {body with blocks := #[], localValues := {}} = .ok ((), setup))
    (finish : VeIR.finishModule setup body refs.length = .ok m)
    (map : buildBlockMap m.blocks = .ok blocks) :
    ∃ atStart : VeIRCore.Block, blocks[if calls.isEmpty then "finish" else "invoke0"]? = some atStart ∧ atStart.args = [] := by
  cases calls with
  | nil =>
    obtain ⟨e⟩ := veir_exit_code_of_parts p layout [] cap setup body refs m blocks runtime header finish map
    exact ⟨e.finish, e.finishAt, e.finishArgs⟩
  | cons inv rest =>
    obtain ⟨i, b, draft, name, args⟩ := invokeZeroDraft p layout inv rest cap _ body refs runtime
    have nonempty := headerNonempty _ _ _ _ _ _ header
    obtain ⟨start, found, arguments, _, _⟩ := veir_finish_body_prefix body setup body m refs.length i b blocks
      nonempty (OutputExtends.refl _) draft finish map
    exact ⟨start, by simpa only [name, List.isEmpty_cons, Bool.false_eq_true, ite_false] using found, arguments.trans args⟩

/-! ## Header execution from successful lowering -/

/-- The emitted header runs from an empty state to the first invocation, or
    to `finish` for an empty invocation list. The certificate is derived
    internally from the same builder output and block map used to execute. -/
theorem veir_header_steps_of_lower (p : Program) (layout : MemoryLayout) (calls : List Invocation) (cap : Nat)
    (m : VeIRModule) (blocks : Blocks) (lowered : VeIR.lower p layout calls cap = .ok m)
    (mapped : buildBlockMap m.blocks = .ok blocks) :
    ∃ (setup body : VeIR.Output) (entry start : VeIRCore.Block) (fuel : Nat) (next : VeIRCore.State),
      (∃ refs, (VeIR.runtime p layout calls cap).run
        {firstLocalSlot := VeIR.firstReturnSlot + calls.length, nextSlot := VeIR.firstReturnSlot + calls.length} = .ok (refs, body) ∧
        (VeIR.header layout body.nextSlot cap (if calls.isEmpty then "finish" else "invoke0")).run
          {body with blocks := #[], localValues := {}} = .ok ((), setup) ∧
        VeIR.finishModule setup body refs.length = .ok m) ∧
      m.blocks[0]? = some entry ∧ blocks["entry"]? = some entry ∧
      blocks[if calls.isEmpty then "finish" else "invoke0"]? = some start ∧ start.args = [] ∧
      Steps blocks m.returnCount ⟨entry, 0, ({} : VeIRCore.State)⟩ fuel ⟨start, 0, next⟩ ∧
      ConstantsLive setup next ∧ RuntimeFixed setup layout body.nextSlot (VeIR.firstReturnSlot + calls.length) cap next ∧
      MemoryMatches layout {} next ∧ TraceMatches cap #[] next ∧
      backingCell next .arena VeIR.trapSlot = some 0 ∧ ∀ i < body.nextSlot, backingCell next .arena i = some 0 := by
  obtain ⟨refs, body, setup, _, total, capLimit, _, _, slotsLimit, _, runtime, header, finish, arity⟩ :=
    veir_lower_parts p layout calls cap m lowered
  obtain ⟨entry, clear, atZero, atEntry, _, _, atGuard, atBody, label, code⟩ :=
    headerCode_of_parts p layout calls cap m blocks refs body setup slotsLimit total capLimit runtime header finish mapped lowered
  obtain ⟨start, destination, noArgs⟩ := headerStart_of_parts p layout calls cap m blocks refs body setup runtime header finish mapped
  have first : VeIR.firstReturnSlot + calls.length ≤ body.nextSlot :=
    (veir_runtime_builder_extends p layout calls cap _ body refs runtime).nextSlot
  have reserved : VeIR.memoryResultSlot < VeIR.firstReturnSlot := by decide
  obtain ⟨fuel, next, ran, live, fixed, bytes, trace, trap, arena⟩ :=
    veir_header_steps setup layout body.nextSlot (VeIR.firstReturnSlot + calls.length) cap blocks m.returnCount
      entry start clear code atGuard atBody (label.symm ▸ destination) noArgs (by omega) (by omega)
  exact ⟨setup, body, entry, start, fuel, next, ⟨refs, runtime, header, finish⟩, atZero, atEntry, destination, noArgs,
    ran, live, fixed, bytes, trace, trap, arena⟩

end Silmaril.Proofs.Machine.BNIL.VeIRSound
