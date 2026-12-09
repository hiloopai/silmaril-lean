module

public import Silmaril.Proofs.Machine.BNIL.VeIRSimulation
public import Silmaril.Proofs.Machine.BNIL.VeIRMemory
import all Silmaril.Proofs.Machine.BNIL.VeIRSimulation
import all Silmaril.Proofs.Machine.BNIL.VeIRBuilder
import all Silmaril.Proofs.Machine.BNIL.VeIRCFG
import all Silmaril.Proofs.Machine.BNIL.VeIRMemory

@[expose] public section

namespace Silmaril.Proofs.Machine.BNIL.VeIRSound

open Silmaril.Machine.BNIL VeIRCore

local instance : LawfulBEq Buffer where
  eq_of_beq := by
    intro a b h
    cases a <;> cases b <;> simp_all [BEq.beq, instBEqBuffer.beq]
  rfl := by
    intro a
    cases a <;> simp [BEq.beq, instBEqBuffer.beq]

/-- The fixed pointers, allocation shapes and initialized backing cells installed
    by the entry code. The activation code initializes the local flag cells.
    Hoisted constants are tracked separately by `ConstantsLive setup`. -/
structure RuntimeFixed (_setup : VeIR.Output) (layout : MemoryLayout)
    (slots firstLocalSlot traceCapacity : Nat) (st : VeIRCore.State) : Prop where
  arenaPtr : st.values["%arena"]? = some (.ptr ⟨.arena, 0⟩)
  arena : ∃ a : Allocation, st.memory[Buffer.arena]? = some a ∧ a.elem = .i64 ∧ a.size = slots ∧
    ∀ i < slots, st.values[s!"%slot{i}"]? = some (.ptr ⟨.arena, (i : Int)⟩) ∧
      (a.cells[i]?).isSome = true
  localInitPtr : st.values["%local_init"]? = some (.ptr ⟨.localInit, 0⟩)
  localInit : ∃ a : Allocation, st.memory[Buffer.localInit]? = some a ∧ a.elem = .i8 ∧ a.size = slots
  localInitSlots : ∀ i, firstLocalSlot ≤ i → i < slots →
    st.values[s!"%slot_init{i}"]? = some (.ptr ⟨.localInit, (i : Int)⟩)
  tracePtr : st.values["%trace"]? = some (.ptr ⟨.trace, 0⟩)
  trace : ∃ a : Allocation, st.memory[Buffer.trace]? = some a ∧ a.elem = .i64 ∧
    a.size = max 1 (traceCapacity * 3) ∧ ∀ k < traceCapacity * 3, (a.cells[k]?).isSome = true
  byteInitPtr : st.values["%byte_init"]? = some (.ptr ⟨.byteInit, 0⟩)
  byteInit : ∃ a : Allocation, st.memory[Buffer.byteInit]? = some a ∧ a.elem = .i8 ∧
    a.size = max 1 layout.totalSize ∧ ∀ k < layout.totalSize, (a.cells[k]?).isSome = true
  regions : ∀ (i : Nat) (r : MemRegion), layout.regions[i]? = some r →
    st.values[s!"%r{i}"]? = some (.ptr ⟨.region i, 0⟩) ∧
    ∃ a : Allocation, st.memory[Buffer.region i]? = some a ∧ a.elem = .i8 ∧ a.size = r.size ∧
      ∀ off < r.size, (a.cells[off]?).isSome = true

/-- Names referenced by the fixed-pointer invariant. Scratch SSA registers
    may be rebound even if an earlier loop iteration left pointers in them. -/
def RuntimePointerName (name : String) : Prop :=
  name ∈ ["%arena", "%local_init", "%trace", "%byte_init"] ∨
    ∃ i : Nat, name = s!"%slot{i}" ∨ name = s!"%slot_init{i}" ∨ name = s!"%r{i}"

private theorem runtime_fixed_values {setup : VeIR.Output} {layout : MemoryLayout} {slots first cap : Nat}
    {s t : VeIRCore.State} (fixed : RuntimeFixed setup layout slots first cap s)
    (kept : ∀ name, RuntimePointerName name → t.values[name]? = s.values[name]?)
    (heap : t.memory = s.memory) : RuntimeFixed setup layout slots first cap t := by
  have save (name : String) (p : Pointer) (known : RuntimePointerName name)
      (atPtr : s.values[name]? = some (.ptr p)) : t.values[name]? = some (.ptr p) :=
    (kept name known).trans atPtr
  refine ⟨save _ _ (.inl (by simp)) fixed.arenaPtr, ?_, save _ _ (.inl (by simp)) fixed.localInitPtr,
    by simpa only [heap] using fixed.localInit, (fun i lo hi => save _ _ (.inr ⟨i, by simp⟩) (fixed.localInitSlots i lo hi)),
    save _ _ (.inl (by simp)) fixed.tracePtr, by simpa only [heap] using fixed.trace,
    save _ _ (.inl (by simp)) fixed.byteInitPtr, by simpa only [heap] using fixed.byteInit, ?_⟩
  · obtain ⟨alloc, atArena, kind, size, cells⟩ := fixed.arena
    exact ⟨alloc, heap ▸ atArena, kind, size, fun i hi => ⟨save _ _ (.inr ⟨i, Or.inl rfl⟩) (cells i hi).1, (cells i hi).2⟩⟩
  · intro i r found
    obtain ⟨ptr, alloc⟩ := fixed.regions i r found
    exact ⟨save _ _ (.inr ⟨i, Or.inr (Or.inr rfl)⟩) ptr, by simpa only [heap] using alloc⟩

/-- The flag buffer follows the region order, including at uninitialized
    addresses. An uninitialized byte places no constraint on its backing value. -/
def MemoryMatches (layout : MemoryLayout) (mem : Memory) (st : VeIRCore.State) : Prop :=
  ∀ (i : Nat) (r : MemRegion), layout.regions[i]? = some r → ∀ off < r.size,
    let prefixSize := (layout.regions.take i).foldl (fun size region => size + region.size) 0
    let byte := mem[r.base + off.toUInt64]?
    backingCell st .byteInit (prefixSize + off) = some (if byte.isSome then 1 else 0) ∧
      ∀ b : UInt8, byte = some b → backingCell st (.region i) off = some b.toUInt64

/-- The runtime records an invocation index. `MemEvent.tag` is the caller's
    tag, which the wire decoder recovers from the invocation list. -/
structure RuntimeEvent where
  invocation : UInt64
  op : MemOp
  address : UInt64
  width : Nat
  value : UInt64
  deriving Inhabited

def RuntimeEvent.header (ev : RuntimeEvent) : UInt64 :=
  (ev.invocation <<< 9) ||| ((ev.op.code <<< 8) ||| ev.width.toUInt64)

def RuntimeEvent.ofMemEvent (invocation : UInt64) (ev : MemEvent) : RuntimeEvent :=
  ⟨invocation, ev.op, ev.addr, ev.width, ev.value⟩

def TraceMatches (traceCapacity : Nat) (tr : Array RuntimeEvent) (st : VeIRCore.State) : Prop :=
  tr.size ≤ traceCapacity ∧ backingCell st .arena VeIR.traceCountSlot = some tr.size.toUInt64 ∧
    ∀ k (hk : k < tr.size),
      backingCell st .trace (3 * k) = some tr[k].header ∧
      backingCell st .trace (3 * k + 1) = some tr[k].address ∧
      backingCell st .trace (3 * k + 2) = some tr[k].value

private theorem runtime_pointer (st : VeIRCore.State) (name : String) (p : Pointer)
    (lookup : st.values[name]? = some (.ptr p)) : st.pointer (VeIR.ptrRef name) = .ok p := by
  simp [VeIRCore.State.pointer, VeIRCore.State.lookup, VeIR.ptrRef, lookup,
    Value.ty, bind, Except.bind, pure, Except.pure]

private theorem runtime_mask64 (word : UInt64) : mask 64 word = word :=
  veir_mask_small w64 word (UInt64.toNat_lt word)

/-- A cached literal is read from the declarations hoisted into module entry. -/
theorem veir_runtime_constant (setup : VeIR.Output) (st : VeIRCore.State)
    (declared : ConstantsDeclared setup) (live : ConstantsLive setup st)
    (n : UInt64) (bits : Nat) (r : Ref) (cached : setup.constants[(bits, n)]? = some r) :
    ∃ w : Width, w.bits = bits ∧ st.integer w r = .ok (mask bits n) := by
  obtain ⟨w, hw, ty, decl⟩ := declared _ _ _ cached
  unfold ConstantsLive at live
  have h := live _ _ _ decl
  rw [hw] at h
  have idempotent : mask bits (mask bits n) = mask bits n := by
    rw [← hw]
    exact veir_mask_small w _ (veir_mask_bound _ _)
  cases r
  cases ty
  rw [idempotent] at h
  exact ⟨w, hw, h⟩

/-- Reading a fixed arena slot through its emitted pointer returns its exact
    backing word. This does not consult the activation's local-init flags. -/
theorem veir_runtime_read_slot {setup : VeIR.Output} {layout : MemoryLayout}
    {slots firstLocalSlot traceCapacity : Nat} {st : VeIRCore.State}
    (fixed : RuntimeFixed setup layout slots firstLocalSlot traceCapacity st)
    (slot : Nat) (bound : slot < slots) (word : UInt64)
    (cell : backingCell st .arena slot = some word) :
    evalOp st (.load .i64 (VeIR.ptrRef s!"%slot{slot}")) = .ok (.int w64 word, st) := by
  obtain ⟨arena, allocated, elem, size, indexed⟩ := fixed.arena
  have ptr := runtime_pointer st _ _ (indexed slot bound).1
  rw [veir_load_backingCell _ _ _ .arena slot arena ptr allocated elem (size ▸ bound), cell]
  rfl

/-- Store through the fixed arena pointer selected by the emitter. The
    resulting state preserves SSA bindings and every other backing cell. -/
theorem veir_runtime_write_slot {setup : VeIR.Output} {layout : MemoryLayout}
    {slots firstLocalSlot traceCapacity : Nat} {st : VeIRCore.State}
    (fixed : RuntimeFixed setup layout slots firstLocalSlot traceCapacity st)
    (slot : Nat) (bound : slot < slots) (r : Ref) (word : UInt64)
    (value : st.integer w64 r = .ok word) :
    ∃ next, execInstruction st (.store .i64 r (VeIR.ptrRef s!"%slot{slot}")) = .ok next ∧
      next.values = st.values ∧ RuntimeFixed setup layout slots firstLocalSlot traceCapacity next ∧
      (∀ b i, backingCell next b i =
        if b = .arena ∧ i = slot then some word else backingCell st b i) := by
  obtain ⟨arena, allocated, elem, size, indexed⟩ := fixed.arena
  have ptr := runtime_pointer st _ _ (indexed slot bound).1
  let updated : Allocation := {arena with cells := arena.cells.insert slot word}
  let next : VeIRCore.State := {st with memory := st.memory.insert .arena updated}
  have run : execInstruction st (.store .i64 r (VeIR.ptrRef s!"%slot{slot}")) = .ok next := by
    have access : checkedAccess st ⟨.arena, (slot : Int)⟩ .i64 = .ok arena := by
      simp [checkedAccess, allocation, allocated, elem, size, bound, bind, Except.bind, pure, Except.pure]
    rw [execInstruction]
    change (do
      let v ← st.integer w64 r
      let p ← st.pointer (VeIR.ptrRef s!"%slot{slot}")
      let a ← checkedAccess st p .i64
      pure {st with memory := st.memory.insert p.buffer {a with cells := a.cells.insert p.offset.toNat v}}) = _
    simp only [value, ptr, bind, Except.bind, access]
    rfl
  obtain ⟨other, runOther, _, framed⟩ :=
    veir_store_backingCell st _ r .i64 .arena slot arena word value ptr allocated elem (size ▸ bound)
  rw [run] at runOther
  cases Except.ok.inj runOther
  refine ⟨next, run, rfl, ?_, framed⟩
  refine {fixed with arena := ?_, localInit := ?_, trace := ?_, byteInit := ?_, regions := ?_}
  · refine ⟨updated, by simp [next], elem, size, ?_⟩
    intro i hi
    refine ⟨(indexed i hi).1, ?_⟩
    by_cases equal : slot = i
    · subst i
      simp [updated]
    · simpa [updated, Std.HashMap.getElem?_insert, equal] using (indexed i hi).2
  · obtain ⟨a, ha, ty, len⟩ := fixed.localInit
    exact ⟨a, by simpa [next, Std.HashMap.getElem?_insert] using ha, ty, len⟩
  · obtain ⟨a, ha, ty, len, cells⟩ := fixed.trace
    exact ⟨a, by simpa [next, Std.HashMap.getElem?_insert] using ha, ty, len, cells⟩
  · obtain ⟨a, ha, ty, len, cells⟩ := fixed.byteInit
    exact ⟨a, by simpa [next, Std.HashMap.getElem?_insert] using ha, ty, len, cells⟩
  · intro i region selected
    obtain ⟨p, a, ha, ty, len, cells⟩ := fixed.regions i region selected
    exact ⟨p, a, by simpa [next, Std.HashMap.getElem?_insert] using ha, ty, len, cells⟩

private theorem constantsLive_of_equal_values {setup : VeIR.Output} {s t : VeIRCore.State}
    (live : ConstantsLive setup s) (same : t.values = s.values) : ConstantsLive setup t := by
  unfold ConstantsLive at live ⊢
  intro name w word decl
  simpa only [VeIRCore.State.integer, VeIRCore.State.lookup, same] using live name w word decl

private theorem step_instruction {blocks : Blocks} {returns : Nat} {block : VeIRCore.Block}
    {i : Nat} {before after : VeIRCore.State} {instr : Instruction}
    (atIndex : block.body[i]? = some instr) (ran : execInstruction before instr = .ok after) :
    step blocks returns ⟨block, i, before⟩ = .ok (.next ⟨block, i + 1, after⟩) := by
  simp [step, atIndex, ran, bind, Except.bind, pure, Except.pure]

private theorem step_empty_branch {blocks : Blocks} {returns : Nat} {block dest : VeIRCore.Block}
    {i : Nat} {s : VeIRCore.State} {label : String} (ended : block.body[i]? = none)
    (branch : block.term = .br ⟨label, []⟩) (found : blocks[label]? = some dest)
    (noArgs : dest.args = []) :
    step blocks returns ⟨block, i, s⟩ = .ok (.next ⟨dest, 0, s⟩) := by
  simp [step, ended, branch, transfer, found, noArgs, bind, Except.bind, pure, Except.pure]

/-- The trap prefix actually writes the arena flag before transferring to
    `finish`. All other cells, including the trace and local flags, survive. -/
theorem veir_trap_to_finish_steps (setup : VeIR.Output) (layout : MemoryLayout)
    (slots firstLocalSlot capacity : Nat) (blocks : Blocks) (returns : Nat)
    (st : VeIRCore.State) (one : Ref) (finish : VeIRCore.Block)
    (live : ConstantsLive setup st) (fixed : RuntimeFixed setup layout slots firstLocalSlot capacity st)
    (room : VeIR.trapSlot < slots) (pool : ConstantsDeclared setup)
    (cached : setup.constants[(64, (1 : UInt64))]? = some one)
    (found : blocks["finish"]? = some finish) (noArgs : finish.args = []) :
    let trap : VeIRCore.Block := ⟨"trap", [], #[.store .i64 one (VeIR.ptrRef s!"%slot{VeIR.trapSlot}")],
      .br ⟨"finish", []⟩⟩
    ∃ next, Steps blocks returns ⟨trap, 0, st⟩ 2 ⟨finish, 0, next⟩ ∧
      ConstantsLive setup next ∧ RuntimeFixed setup layout slots firstLocalSlot capacity next ∧
      backingCell next .arena VeIR.trapSlot = some 1 ∧
      ∀ b i, b ≠ .arena ∨ i ≠ VeIR.trapSlot → backingCell next b i = backingCell st b i := by
  obtain ⟨w, hw, val⟩ := veir_runtime_constant setup st pool live 1 64 one cached
  have eq : w = w64 := by
    cases w
    simp_all only [w64]
  rw [eq, runtime_mask64] at val
  obtain ⟨next, ran, same, fixedNext, cells⟩ :=
    veir_runtime_write_slot fixed VeIR.trapSlot room one 1 val
  refine ⟨next, .next (step_instruction rfl ran)
    (.next (step_empty_branch rfl rfl found noArgs) (.refl _)),
    constantsLive_of_equal_values live same, fixedNext, ?_, ?_⟩
  · rw [cells, ite_eq_left ⟨rfl, rfl⟩]
  · intro b i other
    rw [cells, ite_eq_right]
    rintro ⟨rfl, rfl⟩
    exact other.elim (fun h => h rfl) (fun h => h rfl)

/-- Empty layouts emit a direct access-to-trap edge. The branch does not use
    any of the six access arguments or modify the state. -/
theorem veir_access_empty_steps (blocks : Blocks) (returns : Nat) (st : VeIRCore.State)
    (trap : VeIRCore.Block) (found : blocks["trap"]? = some trap) (noArgs : trap.args = []) :
    let access : VeIRCore.Block := ⟨"access", [VeIR.intRef "%address", VeIR.intRef "%data",
      VeIR.intRef "%width", VeIR.intRef "%little", VeIR.intRef "%op", VeIR.intRef "%resume"],
      #[], .br ⟨"trap", []⟩⟩
    Steps blocks returns ⟨access, 0, st⟩ 1 ⟨trap, 0, st⟩ := by
  exact .next (step_empty_branch rfl rfl found noArgs) (.refl _)

/-- The words written by `resultWire`, with arbitrary backing values in the
    unused part of the trace buffer. -/
def runtimeWire (trap : UInt64) (returns : Array UInt64) (layout : MemoryLayout)
    (mem : Memory) (traceCount : Nat) (traceWords : List UInt64) : List UInt64 :=
  [trap] ++ returns.toList ++ (expectedSnapshot layout mem).map snapshotWord ++
    [traceCount.toUInt64] ++ traceWords

/-- Relates the physical invocation index to the original source event.
    The equality of the full event records includes op, address, width and payload. -/
def TraceTags (calls : List Invocation) (tr : Array RuntimeEvent) (source : Array MemEvent) : Prop :=
  source.size = tr.size ∧ ∀ k (hk : k < source.size),
    ∃ inv : Invocation, calls.toArray[tr[k]!.invocation.toNat]? = some inv ∧
      tr[k]!.invocation.toNat < 2^55 ∧ 0 < source[k].width ∧ source[k].width ≤ 8 ∧
      source[k].tag = inv.tag ∧ tr[k]! = RuntimeEvent.ofMemEvent tr[k]!.invocation source[k]

private theorem regionSizes_fold (regions : List MemRegion) (n : Nat) :
    regions.foldl (fun size region => size + region.size) n =
      n + (regions.map MemRegion.size).sum := by
  induction regions generalizing n with
  | nil => simp
  | cons r rs ih => simp [List.foldl_cons, ih, Nat.add_assoc]

private theorem runtime_snapshot_length (layout : MemoryLayout) (mem : Memory) :
    (expectedSnapshot layout mem).length = layout.totalSize := by
  unfold expectedSnapshot MemoryLayout.totalSize
  rw [regionSizes_fold, Nat.zero_add, List.length_flatMap]
  congr 1
  simp

private theorem list_append_get! {α : Type} [Inhabited α] (leading tail : List α) (i : Nat) :
    (leading ++ tail).toArray[leading.length + i]! = tail[i]! := by
  simp only [LawfulGetElem.getElem!_def, ← Array.getElem?_toList]
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

/-- The canonical finish wire agrees with `decodeWire`. This connects the
    backing trace invariant to the source trace by resolving invocation tags. -/
theorem veir_runtime_wire_matches (layout : MemoryLayout) (calls : List Invocation)
    (capacity : Nat) (mem : Memory) (st : VeIRCore.State)
    (returns : Array UInt64) (tr : Array RuntimeEvent) (source : Array MemEvent)
    (traceWords : List UInt64) (trapped : Bool)
    (returnSize : returns.size = calls.length) (capacityBound : capacity < 2^64)
    (traceSize : traceWords.length = 3 * capacity)
    (words : ∀ i < traceWords.length, backingCell st .trace i = traceWords[i]?)
    (trace : TraceMatches capacity tr st) (tags : TraceTags calls tr source) :
    WireMatches layout calls capacity (runtimeWire (truth trapped) returns layout mem tr.size traceWords)
      trapped returns (expectedSnapshot layout mem) source := by
  let snapshot := (expectedSnapshot layout mem).map snapshotWord
  have snapSize : snapshot.length = layout.totalSize := by simp [snapshot, runtime_snapshot_length]
  let leading := [truth trapped] ++ returns.toList ++ snapshot ++ [tr.size.toUInt64]
  have plen : leading.length = 1 + calls.length + layout.totalSize + 1 := by
    simp only [leading, List.length_append, List.length_singleton, Array.length_toList, returnSize, snapSize]
  have wireEq : runtimeWire (truth trapped) returns layout mem tr.size traceWords = leading ++ traceWords := rfl
  rw [wireEq]
  refine ⟨by simp [plen, traceSize], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ([truth trapped] ++ returns.toList ++ snapshot ++ [tr.size.toUInt64] ++ traceWords).toArray[0]! = _
    simp [List.append_assoc]
  · apply Array.toList_inj.mp
    rw [Array.toList_extract]
    change (([truth trapped] ++ returns.toList ++ snapshot ++ [tr.size.toUInt64] ++ traceWords).extract 1
      (1 + calls.length)) = returns.toList
    simp [List.extract, List.append_assoc, ← returnSize]
  · rw [Array.toList_extract]
    change (([truth trapped] ++ returns.toList ++ snapshot ++ [tr.size.toUInt64] ++ traceWords).extract
      (1 + calls.length) (1 + calls.length + layout.totalSize)) = snapshot
    let lead := [truth trapped] ++ returns.toList
    have leadSize : lead.length = 1 + calls.length := by simp [lead, returnSize, Nat.add_comm]
    change (lead ++ snapshot ++ [tr.size.toUInt64] ++ traceWords).extract _ _ = _
    rw [List.extract, show 1 + calls.length + layout.totalSize - (1 + calls.length) = layout.totalSize by omega,
      ← leadSize, List.append_assoc lead, List.append_assoc lead, List.drop_append_length, ← snapSize]
    simp only [List.append_assoc, List.take_append_length]
  · let data := [truth trapped] ++ returns.toList ++ snapshot
    have length : data.length = 1 + calls.length + layout.totalSize := by
      simp only [data, List.length_append, List.length_singleton, Array.length_toList, returnSize, snapSize]
    change ((data ++ [tr.size.toUInt64] ++ traceWords).toArray[1 + calls.length + layout.totalSize]!).toNat = _
    rw [← length, List.append_assoc, show data.length = data.length + 0 by rfl, list_append_get!]
    change tr.size.toUInt64.toNat = source.size
    rw [veir_toNat_of_lt (Nat.lt_of_le_of_lt trace.1 capacityBound), tags.1]
  · exact tags.1 ▸ trace.1
  · intro k hk
    have idx : k < tr.size := tags.1 ▸ hk
    have used := trace.1
    obtain ⟨inv, installed, fits, pos, wide, tag, eq⟩ := tags.2 k hk
    obtain ⟨h, a, v⟩ := trace.2.2 k idx
    have ev : tr[k]! = tr[k]'idx := getElem!_pos _ _ _
    have src : source[k]! = source[k]'hk := getElem!_pos _ _ _
    rw [ev] at eq installed fits
    have field (j : Nat) (hj : j < 3) (word : UInt64)
        (backing : backingCell st .trace (3 * k + j) = some word) :
        (leading ++ traceWords).toArray[leading.length + (3 * k + j)]! = word := by
      have inside : 3 * k + j < traceWords.length := by rw [traceSize]; omega
      rw [list_append_get!, LawfulGetElem.getElem!_def, ← words _ inside, backing]
    have header := field 0 (by decide) _ (by simpa only [Nat.add_zero] using h)
    rw [Nat.add_zero] at header
    have addr := field 1 (by decide) _ a
    have value := field 2 (by decide) _ v
    refine ⟨tr[k].invocation.toNat, inv, installed, fits, src ▸ tag, src ▸ pos, src ▸ wide, ?_, ?_, ?_⟩
    · rw [← plen, header, src]
      have headerEq := congrArg RuntimeEvent.header eq
      simpa only [RuntimeEvent.header, RuntimeEvent.ofMemEvent, Nat.toUInt64, UInt64.ofNat_toNat] using headerEq
    · rw [← plen, Nat.add_assoc, addr, eq, RuntimeEvent.ofMemEvent, src]
    · rw [← plen, Nat.add_assoc, value, eq, RuntimeEvent.ofMemEvent, src]

/-- The first flag load in the emitted finish block reads the trap slot
    without an initialization guard. -/
theorem veir_finish_flag_step {setup : VeIR.Output} {layout : MemoryLayout}
    {slots firstLocalSlot capacity : Nat} {blocks : Blocks} {returns : Nat}
    {st : VeIRCore.State} {finish : VeIRCore.Block}
    (fixed : RuntimeFixed setup layout slots firstLocalSlot capacity st)
    (room : VeIR.trapSlot < slots) (name : String) (flag : UInt64)
    (emitted : finish.body[0]? = some (.bind name (.load .i64 (VeIR.ptrRef s!"%slot{VeIR.trapSlot}"))))
    (cell : backingCell st .arena VeIR.trapSlot = some flag) :
    let next := {st with values := st.values.insert name (.int w64 flag)}
    step blocks returns ⟨finish, 0, st⟩ = .ok (.next ⟨finish, 1, next⟩) := by
  apply step_instruction emitted
  rw [execInstruction, veir_runtime_read_slot fixed _ room flag cell]
  rfl

/-- `resultWire` starts with exactly the trap flag load when its cache was
    cleared by `begin "finish"` and the flag is below the local slots. -/
theorem veir_resultWire_first_flag (layout : MemoryLayout) (calls capacity : Nat)
    (s out : VeIR.Output) (refs : List Ref) (before : VeIR.DraftBlock)
    (openBlock : s.blocks[s.point]? = some before) (opened : before.term = none)
    (empty : before.body = #[]) (noCache : s.localValues = {})
    (reserved : VeIR.trapSlot < s.firstLocalSlot)
    (emitted : (VeIR.resultWire layout calls capacity).run s = .ok (refs, out)) :
    ∃ block, out.blocks[s.point]? = some block ∧
      block.body[0]? = some (.bind s!"%v{s.nextName}" (.load .i64 (VeIR.ptrRef s!"%slot{VeIR.trapSlot}"))) := by
  let ptr := VeIR.ptrRef s!"%slot{VeIR.trapSlot}"
  let ref := VeIR.intRef s!"%v{s.nextName}"
  let instr := Instruction.bind ref.name (.load .i64 ptr)
  let read : VeIR.Output := {s with
    nextName := s.nextName + 1
    blocks := s.blocks.modify s.point fun b => {b with body := b.body.push instr}
    localValues := s.localValues.insert VeIR.trapSlot ref}
  have hread : (VeIR.readLocal VeIR.trapSlot).run s = .ok (ref, read) := by
    unfold VeIR.readLocal
    rw [StateT.run_bind, StateT.run_get]
    simp only [pure_bind, noCache, Std.HashMap.getElem?_empty]
    rw [StateT.run_bind, StateT.run_get, pure_bind]
    simp only [ge_iff_le, Nat.not_le_of_lt reserved, ite_false]
    rw [StateT.run_bind, VeIR.load, veir_inst]
    rfl
  have extension : OutputExtends read out := by
    have openedRead : OpenPoint read := by
      refine ⟨{before with body := before.body.push instr}, ?_, opened⟩
      simp [read, Array.getElem?_modify, openBlock]
    have cached : read.localValues[VeIR.trapSlot]? = some ref := by simp [read]
    refine (veir_resultWire_mono layout calls capacity read refs out openedRead ?_).1
    rw [VeIR.resultWire, StateT.run_bind, veir_readLocal_cacheHit _ _ _ cached]
    rw [VeIR.resultWire, StateT.run_bind, hread] at emitted
    exact emitted
  let loaded := {before with body := before.body.push instr}
  have atRead : read.blocks[s.point]? = some loaded := by simp [read, Array.getElem?_modify, openBlock, loaded]
  obtain ⟨block, found, extendsBlock⟩ := extension.blocks s.point loaded atRead
  obtain ⟨later, body⟩ := extendsBlock.body
  refine ⟨block, found, ?_⟩
  rw [← Array.getElem?_toList, ← body]
  simp [loaded, empty, instr, ref, ptr, VeIR.intRef]

private theorem integer_insert (s : VeIRCore.State) (w : Width) (r : Ref) (v : UInt64)
    (typed : r.ty = .int w) :
    ({s with values := s.values.insert r.name (.int w v)} : VeIRCore.State).integer w r = .ok v := by
  simp [VeIRCore.State.integer, VeIRCore.State.lookup, typed, Value.ty,
    bind, Except.bind, pure, Except.pure]

private theorem integer_insert_other (s : VeIRCore.State) (name : String) (v : Value) (w : Width)
    (r : Ref) (other : name ≠ r.name) :
    ({s with values := s.values.insert name v} : VeIRCore.State).integer w r = s.integer w r := by
  simp [VeIRCore.State.integer, VeIRCore.State.lookup, Std.HashMap.getElem?_insert, other]

private theorem step_empty_cond {blocks : Blocks} {returns : Nat} {block dest : VeIRCore.Block}
    {i : Nat} {s : VeIRCore.State} {test : Ref} {yes no : String} {b : Bool}
    (ended : block.body[i]? = none) (term : block.term = .condBr test ⟨yes, []⟩ ⟨no, []⟩)
    (bit : s.integer w1 test = .ok (truth b))
    (found : blocks[if b then yes else no]? = some dest) (noArgs : dest.args = []) :
    step blocks returns ⟨block, i, s⟩ = .ok (.next ⟨dest, 0, s⟩) := by
  cases b <;> simp_all [step, transfer, truth, bind, Except.bind, pure, Except.pure]

/-- The i64 unsigned guard shared by `clear` and `event` takes the branch
    selected by the concrete operands, and executes without touching memory. -/
theorem veir_runtime_ult_steps (blocks : Blocks) (returns : Nat) (block dest : VeIRCore.Block)
    (st : VeIRCore.State) (i : Nat) (lhs rhs : Ref) (a b : UInt64) (testName yes no : String)
    (left : st.integer w64 lhs = .ok a) (right : st.integer w64 rhs = .ok b)
    (cmp : block.body[i]? = some (.bind testName (.icmp .ult w64 lhs rhs)))
    (ended : block.body[i + 1]? = none)
    (term : block.term = .condBr (VeIR.intRef testName w1) ⟨yes, []⟩ ⟨no, []⟩)
    (found : blocks[if a < b then yes else no]? = some dest) (noArgs : dest.args = []) :
    let next := {st with values := st.values.insert testName (.int w1 (truth (a < b)))}
    Steps blocks returns ⟨block, i, st⟩ 2 ⟨dest, 0, next⟩ := by
  have compared : execInstruction st (.bind testName (.icmp .ult w64 lhs rhs)) =
      .ok {st with values := st.values.insert testName (.int w1 (truth (a < b)))} := by
    simp [execInstruction, evalOp, left, right, evalPred, bind, Except.bind, pure, Except.pure]
  have bit := integer_insert st w1 (VeIR.intRef testName w1) (truth (a < b)) rfl
  have chosen : blocks[if (decide (a < b) : Bool) then yes else no]? = some dest := by
    simpa only [decide_eq_true_eq] using found
  exact .next (step_instruction cmp compared)
    (.next (step_empty_cond ended term bit chosen noArgs) (.refl _))

/-- The emitted trace-capacity check takes the trap edge at capacity. Any
    successful byte-loop steps that preceded it are left intact. -/
theorem veir_event_overflow_steps (blocks : Blocks) (returns : Nat) (trap : VeIRCore.Block)
    (setup : VeIR.Output) (layout : MemoryLayout) (slots firstLocalSlot capacity : Nat)
    (st : VeIRCore.State) (countName testName : String) (capacityRef : Ref)
    (fixed : RuntimeFixed setup layout slots firstLocalSlot capacity st)
    (traceRoom : VeIR.traceCountSlot < slots) (tr : Array RuntimeEvent)
    (trace : TraceMatches capacity tr st) (full : capacity ≤ tr.size)
    (capRead : st.integer w64 capacityRef = .ok capacity.toUInt64)
    (capDistinct : countName ≠ capacityRef.name)
    (found : blocks["trap"]? = some trap) (noArgs : trap.args = []) :
    let count := VeIR.intRef countName
    let event : VeIRCore.Block := ⟨"event", [],
      #[.bind countName (.load .i64 (VeIR.ptrRef s!"%slot{VeIR.traceCountSlot}")),
        .bind testName (.icmp .ult w64 count capacityRef)],
      .condBr (VeIR.intRef testName w1) ⟨"writeTrace", []⟩ ⟨"trap", []⟩⟩
    ∃ next, Steps blocks returns ⟨event, 0, st⟩ 3 ⟨trap, 0, next⟩ ∧
      next.memory = st.memory ∧ ∀ name, name ≠ testName → name ≠ countName →
        next.values[name]? = st.values[name]? := by
  let count := VeIR.intRef countName
  let loaded := {st with values := st.values.insert countName (.int w64 tr.size.toUInt64)}
  have load : execInstruction st (.bind countName (.load .i64 (VeIR.ptrRef s!"%slot{VeIR.traceCountSlot}"))) =
      .ok loaded := by
    rw [execInstruction, veir_runtime_read_slot fixed _ traceRoom _ trace.2.1]
    rfl
  have read : loaded.integer w64 count = .ok tr.size.toUInt64 := integer_insert st w64 count tr.size.toUInt64 rfl
  have cap : loaded.integer w64 capacityRef = .ok capacity.toUInt64 :=
    (integer_insert_other st _ _ _ _ capDistinct).trans capRead
  have eq := Nat.le_antisymm trace.1 full
  have branch : ¬tr.size.toUInt64 < capacity.toUInt64 := by rw [eq]; exact UInt64.lt_irrefl _
  have chosen : blocks[if tr.size.toUInt64 < capacity.toUInt64 then "writeTrace" else "trap"]? = some trap := by
    simp only [branch, ite_false, found]
  refine ⟨_, .next (step_instruction rfl load)
    (veir_runtime_ult_steps blocks returns _ trap loaded 1 count capacityRef _ _ testName _ _
      read cap rfl rfl rfl chosen noArgs), rfl, ?_⟩
  intro name notTest notCount
  simp [loaded, Std.HashMap.getElem?_insert, Ne.symm notTest, Ne.symm notCount]

/-- The trap fragment in `VeIR.runtime` contributes the exact single-store
    block used by `veir_trap_to_finish_steps`. -/
theorem veir_trap_emitted (s out : VeIR.Output) (reserved : VeIR.trapSlot < s.firstLocalSlot)
    (ran : ((do
      VeIR.begin "trap"
      VeIR.writeLocal VeIR.trapSlot (← VeIR.lit 1)
      VeIR.branch "finish") : VeIR.Emit Unit).run s = .ok ((), out)) :
    ∃ one : Ref, out.constants[(64, (1 : UInt64))]? = some one ∧
      out.blocks[s.blocks.size]? = some ⟨"trap", [],
        #[.store .i64 one (VeIR.ptrRef s!"%slot{VeIR.trapSlot}")], some (.br ⟨"finish", []⟩)⟩ := by
  let draft : VeIR.DraftBlock := ⟨"trap", [], #[], none⟩
  let started := {s with point := s.blocks.size, blocks := s.blocks.push draft, localValues := {}}
  have begun : (VeIR.begin "trap").run s = .ok ((), started) := rfl
  rw [StateT.run_bind, begun] at ran
  change ((VeIR.lit 1).run started >>= _) = _ at ran
  obtain ⟨⟨r, litState⟩, literal, rest⟩ := veir_except_bind_ok ran
  have key : (VeIR.constant (1 : UInt64) 64).run started = .ok (r, litState) := literal
  obtain ⟨kept, point⟩ := veir_constant_blocks _ _ _ _ _ key
  have reservedLit : VeIR.trapSlot < litState.firstLocalSlot := by
    unfold VeIR.constant at key
    rw [StateT.run_bind, StateT.run_get] at key
    simp only [pure_bind] at key
    split at key
    · cases Except.ok.inj key
      exact reserved
    · cases Except.ok.inj key
      exact reserved
  have cached : litState.constants[(64, (1 : UInt64))]? = some r := by
    unfold VeIR.constant at key
    rw [StateT.run_bind, StateT.run_get] at key
    simp only [pure_bind] at key
    split at key
    · rename_i h
      cases Except.ok.inj key
      exact h
    · cases Except.ok.inj key
      simp
  have emitted : (VeIR.writeLocal VeIR.trapSlot r).run litState =
      .ok ((), {litState with
        blocks := litState.blocks.modify litState.point fun b =>
          {b with body := b.body.push (.store .i64 r (VeIR.ptrRef s!"%slot{VeIR.trapSlot}"))}
        localValues := litState.localValues.insert VeIR.trapSlot r}) := by
    unfold VeIR.writeLocal
    rw [StateT.run_bind]
    simp only [VeIR.store, VeIR.addInstruction, StateT.run_modify, pure_bind]
    rw [StateT.run_bind, StateT.run_get]
    simp only [pure_bind, Nat.not_le_of_lt reservedLit, ge_iff_le, ite_false]
    rfl
  change ((VeIR.writeLocal VeIR.trapSlot r >>= fun _ => VeIR.branch "finish").run litState) = _ at rest
  rw [StateT.run_bind, emitted] at rest
  cases Except.ok.inj rest
  refine ⟨r, cached, ?_⟩
  simp [point, kept, started, draft, Array.getElem_modify_self]

/-- In an empty layout `memoryRuntime` emits just the access block and its
    direct trap branch. -/
theorem veir_access_empty_emitted (s out : VeIR.Output) (capacity : Nat)
    (emitted : (VeIR.memoryRuntime ⟨[]⟩ capacity).run s = .ok ((), out)) :
    out.blocks[s.blocks.size]? = some ⟨"access",
      [VeIR.intRef "%address", VeIR.intRef "%data", VeIR.intRef "%width", VeIR.intRef "%little",
        VeIR.intRef "%op", VeIR.intRef "%resume"], #[], some (.br ⟨"trap", []⟩)⟩ := by
  cases Except.ok.inj emitted
  simp [Array.getElem_modify_self]

private theorem runtime_lookup_integer (s : VeIRCore.State) (w : Width) (r : Ref) (v : UInt64)
    (read : s.integer w r = .ok v) : s.lookup r = .ok (.int w v) := by
  unfold VeIRCore.State.integer at read
  cases hl : s.lookup r with
  | error e => rw [hl] at read; cases read
  | ok val =>
    rw [hl] at read
    cases val with
    | ptr p => cases read
    | int width word =>
      by_cases eq : width = w
      · subst width
        simp [bind, Except.bind, pure, Except.pure] at read
        simp only [read]
      · simp [bind, Except.bind, eq] at read

private theorem transfer_integer {blocks : Blocks} {s : VeIRCore.State} {label : String}
    {dest : VeIRCore.Block} {arg ref : Ref} {word : UInt64}
    (found : blocks[label]? = some dest) (args : dest.args = [arg])
    (typed : arg.ty = .int w64) (read : s.integer w64 ref = .ok word) :
    transfer blocks s ⟨label, [ref]⟩ =
      .ok ⟨dest, 0, {s with values := s.values.insert arg.name (.int w64 word)}⟩ := by
  have h := runtime_lookup_integer s w64 ref word read
  simp [transfer, found, args, h, typed, Value.ty, bind, Except.bind, pure, Except.pure]

/-- One iteration of the header's `clearStep` writes zero at the current
    trace index and carries its successor on the edge back to `clear`. -/
theorem veir_clear_iteration_steps (blocks : Blocks) (returns : Nat) (st : VeIRCore.State)
    (i : Nat) (alloc : Allocation) (clear : VeIRCore.Block) (zero one : Ref)
    (ptrName nextName : String)
    (tracePtr : st.pointer (VeIR.ptrRef "%trace") = .ok ⟨.trace, 0⟩)
    (traceAlloc : st.memory[Buffer.trace]? = some alloc) (elem : alloc.elem = .i64)
    (inside : i < alloc.size) (fits : i < 2^63)
    (index : st.integer w64 (VeIR.intRef "%clearIndex") = .ok i.toUInt64)
    (readsZero : st.integer w64 zero = .ok 0) (readsOne : st.integer w64 one = .ok 1)
    (ptrFresh : ∀ name ∈ ["%clearIndex", zero.name, one.name], ptrName ≠ name)
    (back : blocks["clear"]? = some clear) (args : clear.args = [VeIR.intRef "%clearIndex"]) :
    let clearStep : VeIRCore.Block := ⟨"clearStep", [],
      #[.bind ptrName (.gepDyn .i64 (VeIR.ptrRef "%trace") (VeIR.intRef "%clearIndex")),
        .store .i64 zero (VeIR.ptrRef ptrName),
        .bind nextName (.binop .add w64 (VeIR.intRef "%clearIndex") one)],
      .br ⟨"clear", [VeIR.intRef nextName]⟩⟩
    let next : VeIRCore.State := ⟨
      ((st.values.insert ptrName (.ptr ⟨.trace, (i : Int)⟩)).insert nextName (.int w64 (i + 1).toUInt64))
        |>.insert "%clearIndex" (.int w64 (i + 1).toUInt64),
      st.memory.insert .trace {alloc with cells := alloc.cells.insert i 0}⟩
    Steps blocks returns ⟨clearStep, 0, st⟩ 4 ⟨clear, 0, next⟩ := by
  let pointer : Pointer := ⟨.trace, (i : Int)⟩
  let afterPtr := {st with values := st.values.insert ptrName (.ptr pointer)}
  let stored := {afterPtr with memory := st.memory.insert .trace {alloc with cells := alloc.cells.insert i 0}}
  let afterInc := {stored with values := stored.values.insert nextName (.int w64 (i + 1).toUInt64)}
  have idxNat := veir_toNat_of_lt (show i < 2^64 by omega)
  have gep : evalOp st (.gepDyn .i64 (VeIR.ptrRef "%trace") (VeIR.intRef "%clearIndex")) =
      .ok (.ptr pointer, st) := by
    have run := veir_gep_backingCell st .i64 (VeIR.ptrRef "%trace") (VeIR.intRef "%clearIndex")
      .trace 0 i.toUInt64 alloc tracePtr index (by rwa [idxNat]) traceAlloc elem
    simpa only [idxNat, Nat.zero_add] using run
  have bindPtr : execInstruction st (.bind ptrName (.gepDyn .i64 (VeIR.ptrRef "%trace")
      (VeIR.intRef "%clearIndex"))) = .ok afterPtr := by
    rw [execInstruction, gep]
    rfl
  have readZero : afterPtr.integer w64 zero = .ok 0 :=
    (integer_insert_other st _ _ _ _ (ptrFresh _ (by simp))).trans readsZero
  have readOne : stored.integer w64 one = .ok 1 :=
    (integer_insert_other st _ _ _ _ (ptrFresh _ (by simp))).trans readsOne
  have readIndex : stored.integer w64 (VeIR.intRef "%clearIndex") = .ok i.toUInt64 :=
    (integer_insert_other st _ _ _ _ (ptrFresh _ (by simp [VeIR.intRef]))).trans index
  have resolved : afterPtr.pointer (VeIR.ptrRef ptrName) = .ok pointer :=
    runtime_pointer afterPtr _ _ (by simp [afterPtr])
  have checked : checkedAccess afterPtr pointer .i64 = .ok alloc := by
    simp [checkedAccess, allocation, pointer, afterPtr, traceAlloc, elem, inside,
      bind, Except.bind, pure, Except.pure]
  have store : execInstruction afterPtr (.store .i64 zero (VeIR.ptrRef ptrName)) = .ok stored := by
    rw [execInstruction]
    change (do
      let v ← afterPtr.integer w64 zero
      let p ← afterPtr.pointer (VeIR.ptrRef ptrName)
      let a ← checkedAccess afterPtr p .i64
      pure {afterPtr with memory := afterPtr.memory.insert p.buffer {a with cells := a.cells.insert p.offset.toNat v}}) = _
    simp only [readZero, resolved, bind, Except.bind, checked]
    rfl
  have addWord : i.toUInt64 + 1 = (i + 1).toUInt64 := by
    apply UInt64.toNat_inj.mp
    simp [UInt64.toNat_add, idxNat, Nat.mod_eq_of_lt (show i + 1 < 2^64 by omega)]
  have inc : execInstruction stored (.bind nextName (.binop .add w64 (VeIR.intRef "%clearIndex") one)) =
      .ok afterInc := by
    have plus : evalBin .add w64 i.toUInt64 1 = .ok (i + 1).toUInt64 := by
      change (Except.ok (mask 64 (i.toUInt64 + 1)) : Except String UInt64) = _
      rw [runtime_mask64, addWord]
    simp only [execInstruction, evalOp, readIndex, readOne, plus, bind, Except.bind, pure, Except.pure]
    rfl
  have readNext : afterInc.integer w64 (VeIR.intRef nextName) = .ok (i + 1).toUInt64 :=
    integer_insert stored w64 (VeIR.intRef nextName) (i + 1).toUInt64 rfl
  have moved := transfer_integer back args rfl readNext
  refine .next (step_instruction rfl bindPtr) (.next (step_instruction rfl store)
    (.next (step_instruction rfl inc) (.next ?_ (.refl _))))
  simp only [step]
  change (do let frame ← transfer blocks afterInc ⟨"clear", [VeIR.intRef nextName]⟩; pure (Step.next frame)) = _
  rw [moved]
  rfl

/-- References spanning the two blocks of the header's trace clearing loop. -/
structure ClearCode where
  size : Ref
  zero : Ref
  one : Ref
  testName : String
  ptrName : String
  nextName : String
  start : String

def ClearCode.guard (c : ClearCode) : VeIRCore.Block :=
  ⟨"clear", [VeIR.intRef "%clearIndex"],
    #[.bind c.testName (.icmp .ult w64 (VeIR.intRef "%clearIndex") c.size)],
    .condBr (VeIR.intRef c.testName w1) ⟨"clearStep", []⟩ ⟨c.start, []⟩⟩

def ClearCode.body (c : ClearCode) : VeIRCore.Block :=
  ⟨"clearStep", [],
    #[.bind c.ptrName (.gepDyn .i64 (VeIR.ptrRef "%trace") (VeIR.intRef "%clearIndex")),
      .store .i64 c.zero (VeIR.ptrRef c.ptrName),
      .bind c.nextName (.binop .add w64 (VeIR.intRef "%clearIndex") c.one)],
    .br ⟨"clear", [VeIR.intRef c.nextName]⟩⟩

def ClearCode.writes (c : ClearCode) : List String :=
  [c.testName, c.ptrName, c.nextName, "%clearIndex"]

/-- From the first `clear` test onward the actual guard, store and back edge
    zero the trace and transfer to the start block, even at capacity zero. -/
theorem veir_clear_loop_steps (blocks : Blocks) (returns : Nat) (c : ClearCode)
    (start : VeIRCore.Block) (words i : Nat) (st : VeIRCore.State) (alloc : Allocation)
    (guard : blocks["clear"]? = some c.guard) (body : blocks["clearStep"]? = some c.body)
    (destination : blocks[c.start]? = some start) (noArgs : start.args = [])
    (testFresh : c.testName ≠ "%clearIndex") (ptrFresh : c.ptrName ≠ "%clearIndex")
    (stable : ∀ name ∈ [c.size.name, c.zero.name, c.one.name, "%trace"], name ∉ c.writes)
    (limit : words < 2^63) (upto : i ≤ words)
    (tracePtr : st.values["%trace"]? = some (.ptr ⟨.trace, 0⟩))
    (traceAlloc : st.memory[Buffer.trace]? = some alloc) (elem : alloc.elem = .i64)
    (size : alloc.size = max 1 words) (zeros : ∀ k < i, alloc.cells[k]? = some 0)
    (index : st.integer w64 (VeIR.intRef "%clearIndex") = .ok i.toUInt64)
    (readsSize : st.integer w64 c.size = .ok words.toUInt64)
    (readsZero : st.integer w64 c.zero = .ok 0) (readsOne : st.integer w64 c.one = .ok 1) :
    ∃ fuel next cleared, Steps blocks returns ⟨c.guard, 0, st⟩ fuel ⟨start, 0, next⟩ ∧
      next.memory[Buffer.trace]? = some cleared ∧ cleared.elem = .i64 ∧ cleared.size = max 1 words ∧
      (∀ k < words, cleared.cells[k]? = some 0) ∧
      (∀ b : Buffer, b ≠ .trace → next.memory[b]? = st.memory[b]?) ∧
      ∀ name ∉ c.writes, next.values[name]? = st.values[name]? := by
  have idxNat := veir_toNat_of_lt (show i < 2^64 by omega)
  have sizeNat := veir_toNat_of_lt (show words < 2^64 by omega)
  have guardTest : i.toUInt64 < words.toUInt64 ↔ i < words := by
    rw [UInt64.lt_iff_toNat_lt, idxNat, sizeNat]
  by_cases more : i < words
  · have condition := guardTest.mpr more
    let tested : VeIRCore.State := {st with values := st.values.insert c.testName (.int w1 (truth true))}
    have choose : blocks[if i.toUInt64 < words.toUInt64 then "clearStep" else c.start]? = some c.body := by
      rw [ite_eq_left condition]; exact body
    have testSteps : Steps blocks returns ⟨c.guard, 0, st⟩ 2 ⟨c.body, 0, tested⟩ := by
      simpa only [condition, decide_true] using veir_runtime_ult_steps blocks returns c.guard c.body st 0
        (VeIR.intRef "%clearIndex") c.size _ _ c.testName "clearStep" c.start index readsSize rfl rfl rfl choose rfl
    have stableTest (name : String) (h : name ∉ c.writes) : tested.values[name]? = st.values[name]? := by
      have different : c.testName ≠ name := fun eq => h (by simp [ClearCode.writes, ← eq])
      simp [tested, Std.HashMap.getElem?_insert, different]
    have indexTest : tested.integer w64 (VeIR.intRef "%clearIndex") = .ok i.toUInt64 :=
      (integer_insert_other st _ _ _ _ testFresh).trans index
    have zeroTest : tested.integer w64 c.zero = .ok 0 := by
      unfold VeIRCore.State.integer VeIRCore.State.lookup at readsZero ⊢
      rwa [stableTest c.zero.name (stable c.zero.name (by simp))]
    have oneTest : tested.integer w64 c.one = .ok 1 := by
      unfold VeIRCore.State.integer VeIRCore.State.lookup at readsOne ⊢
      rwa [stableTest c.one.name (stable c.one.name (by simp))]
    have ptrTest : tested.pointer (VeIR.ptrRef "%trace") = .ok ⟨.trace, 0⟩ :=
      runtime_pointer tested _ _ ((stableTest _ (stable _ (by simp))).trans tracePtr)
    have fresh : ∀ name ∈ ["%clearIndex", c.zero.name, c.one.name], c.ptrName ≠ name := by
      intro name mem eq
      simp at mem
      rcases mem with h | h | h
      · exact ptrFresh (eq.trans h)
      · exact stable c.zero.name (by simp) (by simp [ClearCode.writes, (eq.trans h).symm])
      · exact stable c.one.name (by simp) (by simp [ClearCode.writes, (eq.trans h).symm])
    let a := {alloc with cells := alloc.cells.insert i 0}
    let after : VeIRCore.State := ⟨
      ((tested.values.insert c.ptrName (.ptr ⟨.trace, (i : Int)⟩)).insert c.nextName (.int w64 (i + 1).toUInt64))
        |>.insert "%clearIndex" (.int w64 (i + 1).toUInt64),
      st.memory.insert .trace a⟩
    have inside : i < alloc.size := by rw [size]; omega
    have advance : Steps blocks returns ⟨c.body, 0, tested⟩ 4 ⟨c.guard, 0, after⟩ :=
      veir_clear_iteration_steps blocks returns tested i alloc c.guard c.zero c.one _ _ ptrTest traceAlloc
        elem inside (by omega) indexTest zeroTest oneTest fresh guard rfl
    have aLookup : after.memory[Buffer.trace]? = some a := by simp [after]
    have aZero (k : Nat) (hk : k < i + 1) : a.cells[k]? = some 0 := by
      by_cases equal : i = k
      · subst k; simp [a]
      · have before := zeros k (by omega)
        simpa [a, Std.HashMap.getElem?_insert, equal] using before
    have afterValues (name : String) (h : name ∉ c.writes) : after.values[name]? = st.values[name]? := by
      have h' : c.ptrName ≠ name ∧ c.nextName ≠ name ∧ "%clearIndex" ≠ name := by
        simp only [ClearCode.writes, List.mem_cons, not_or] at h
        exact ⟨Ne.symm h.2.1, Ne.symm h.2.2.1, Ne.symm h.2.2.2.1⟩
      simp [after, Std.HashMap.getElem?_insert, h'.1, h'.2.1, h'.2.2, stableTest name h]
    have afterInteger (r : Ref) (word : UInt64) (h : r.name ∉ c.writes) (read : st.integer w64 r = .ok word) :
        after.integer w64 r = .ok word := by
      simpa only [VeIRCore.State.integer, VeIRCore.State.lookup, afterValues _ h] using read
    have afterIndex : after.integer w64 (VeIR.intRef "%clearIndex") = .ok (i + 1).toUInt64 :=
      integer_insert ⟨_, after.memory⟩ w64 (VeIR.intRef "%clearIndex") (i + 1).toUInt64 rfl
    obtain ⟨fuel, final, cleared, steps, allocFinal, ty, len, cells, keepMem, keepVals⟩ :=
      veir_clear_loop_steps blocks returns c start words (i + 1) after a guard body destination noArgs
        testFresh ptrFresh stable limit (by omega) ((afterValues _ (stable _ (by simp))).trans tracePtr)
        aLookup elem size aZero afterIndex
        (afterInteger _ _ (stable _ (by simp)) readsSize)
        (afterInteger _ _ (stable _ (by simp)) readsZero)
        (afterInteger _ _ (stable _ (by simp)) readsOne)
    refine ⟨2 + 4 + fuel, final, cleared, (testSteps.trans advance).trans steps,
      allocFinal, ty, len, cells, ?_, fun name h => (keepVals name h).trans (afterValues name h)⟩
    intro b h
    rw [keepMem b h]
    simp [after, Std.HashMap.getElem?_insert, Ne.symm h]
  · let final : VeIRCore.State := {st with values := st.values.insert c.testName (.int w1 (truth false))}
    have condition : ¬i.toUInt64 < words.toUInt64 := fun h => more (guardTest.mp h)
    have choose : blocks[if i.toUInt64 < words.toUInt64 then "clearStep" else c.start]? = some start := by
      rw [ite_eq_right condition]; exact destination
    have testSteps : Steps blocks returns ⟨c.guard, 0, st⟩ 2 ⟨start, 0, final⟩ := by
      simpa only [condition, decide_false] using veir_runtime_ult_steps blocks returns c.guard start st 0
        (VeIR.intRef "%clearIndex") c.size _ _ c.testName "clearStep" c.start index readsSize rfl rfl rfl choose noArgs
    refine ⟨2, final, alloc, testSteps, traceAlloc, elem, size, ?_, fun _ _ => rfl, ?_⟩
    · exact fun k hk => zeros k (by omega)
    · intro name h
      have different : c.testName ≠ name := fun eq => h (by simp [ClearCode.writes, ← eq])
      simp [final, Std.HashMap.getElem?_insert, different]
termination_by words - i

private theorem entry_constants (blocks : Blocks) (returns : Nat) (entry : VeIRCore.Block)
    (code : List Instruction) (i : Nat) (st : VeIRCore.State)
    (onlyConstants : ∀ instr ∈ code, ∃ name w v, instr = .bind name (.const w v))
    (unique : (code.flatMap instructionDefinitions).Nodup)
    (placed : ∀ j instr, code[j]? = some instr → entry.body[i + j]? = some instr) :
    ∃ next, Steps blocks returns ⟨entry, i, st⟩ code.length ⟨entry, i + code.length, next⟩ ∧
      next.memory = st.memory ∧
      (∀ name ∉ code.flatMap instructionDefinitions, next.values[name]? = st.values[name]?) ∧
      ∀ name w v, Instruction.bind name (.const w v) ∈ code →
        next.values[name]? = some (.int w (mask w.bits v)) := by
  induction code generalizing i st with
  | nil => exact ⟨st, .refl _, rfl, fun _ _ => rfl, by simp⟩
  | cons instr tail ih =>
    obtain ⟨name, w, v, rfl⟩ := onlyConstants instr List.mem_cons_self
    simp only [List.flatMap_cons, instructionDefinitions, List.singleton_append, List.nodup_cons] at unique
    let bound : VeIRCore.State := {st with values := st.values.insert name (.int w (mask w.bits v))}
    have first : entry.body[i]? = some (.bind name (.const w v)) := placed 0 _ rfl
    have later (j : Nat) (instr : Instruction) (atIndex : tail[j]? = some instr) :
        entry.body[i + 1+j]? = some instr := by
      rw [Nat.add_assoc, Nat.add_comm 1]
      exact placed (j + 1) instr atIndex
    obtain ⟨next, steps, unchanged, outside, live⟩ := ih (i + 1) bound
      (fun ins mem => onlyConstants ins (List.mem_cons_of_mem _ mem)) unique.2 later
    have ran : execInstruction st (.bind name (.const w v)) = .ok bound := rfl
    have allSteps := Steps.next (step_instruction first ran) steps
    rw [Nat.add_assoc, Nat.add_comm 1] at allSteps
    refine ⟨next, allSteps, unchanged, ?_, ?_⟩
    · intro ref h
      simp only [List.flatMap_cons, instructionDefinitions, List.singleton_append, List.mem_cons, not_or] at h
      rw [outside _ h.2]
      simp [bound, Std.HashMap.getElem?_insert, Ne.symm h.1]
    · intro n width word h
      simp only [List.mem_cons] at h
      rcases h with eq | later
      · cases eq
        rw [outside _ unique.1]
        simp [bound]
      · exact live _ _ _ later

/-- The instructions prepended by `finishModule` establish `ConstantsLive`
    before any entry allocations have executed. SSA uniqueness comes
    from `veir_checkDefinitions_sound` on the assembled module. -/
theorem veir_entry_constant_steps (blocks : Blocks) (returns : Nat) (setup : VeIR.Output)
    (draft : VeIR.DraftBlock) (term : Terminator)
    (onlyConstants : ∀ instr ∈ setup.constantDecls.toList,
      ∃ name w v, instr = .bind name (.const w v))
    (unique : (setup.constantDecls.toList.flatMap instructionDefinitions).Nodup) :
    let entry : VeIRCore.Block := ⟨draft.label, draft.args, setup.constantDecls ++ draft.body, term⟩
    ∃ next, Steps blocks returns ⟨entry, 0, ({} : VeIRCore.State)⟩ setup.constantDecls.size
      ⟨entry, setup.constantDecls.size, next⟩ ∧
      next.memory = {} ∧ ConstantsLive setup next := by
  let entry : VeIRCore.Block := ⟨draft.label, draft.args, setup.constantDecls ++ draft.body, term⟩
  have placed (j : Nat) (instr : Instruction) (h : setup.constantDecls.toList[j]? = some instr) :
      entry.body[0+j]? = some instr := by
    have inside := (List.getElem?_eq_some_iff.mp h).1
    rw [Nat.zero_add, Array.getElem?_append_left (by simpa using inside)]
    simpa using h
  obtain ⟨next, ran, unchanged, _, live⟩ :=
    entry_constants blocks returns entry setup.constantDecls.toList 0 {} onlyConstants unique placed
  refine ⟨next, by simpa only [Array.length_toList, Nat.zero_add] using ran, unchanged, ?_⟩
  unfold ConstantsLive
  intro name w word declared
  simp [VeIRCore.State.integer, VeIRCore.State.lookup, live name w word declared, Value.ty,
    bind, Except.bind, pure, Except.pure]

/-- Updating the three fields for one event and incrementing the count
    extends the runtime trace without changing the prior records. -/
theorem veir_trace_matches_push {capacity : Nat} {st next : VeIRCore.State}
    {tr : Array RuntimeEvent} (ev : RuntimeEvent) (room : tr.size < capacity)
    (old : TraceMatches capacity tr st)
    (unchanged : ∀ i < 3 * tr.size, backingCell next .trace i = backingCell st .trace i)
    (count : backingCell next .arena VeIR.traceCountSlot = some (tr.size + 1).toUInt64)
    (header : backingCell next .trace (3 * tr.size) = some ev.header)
    (address : backingCell next .trace (3 * tr.size + 1) = some ev.address)
    (value : backingCell next .trace (3 * tr.size + 2) = some ev.value) :
    TraceMatches capacity (tr.push ev) next := by
  refine ⟨by simpa only [Array.size_push] using Nat.succ_le_of_lt room, by simpa only [Array.size_push] using count, ?_⟩
  intro k hk
  by_cases inside : k < tr.size
  · have sized : (tr.push ev)[k] = tr[k] := Array.getElem_push_lt inside
    rw [sized, unchanged _ (by omega), unchanged _ (by omega), unchanged _ (by omega)]
    exact old.2.2 k inside
  · have equal : k = tr.size := by rw [Array.size_push] at hk; omega
    subst k
    simpa only [Array.getElem_push_eq] using And.intro header (And.intro address value)

/-- Once entry has cleared the flags, every BNIL byte is uninitialized. -/
theorem veir_memory_matches_empty (layout : MemoryLayout) (st : VeIRCore.State)
    (cleared : ∀ (i : Nat) (r : MemRegion), layout.regions[i]? = some r → ∀ off < r.size,
      backingCell st .byteInit
        ((layout.regions.take i).foldl (fun size region => size + region.size) 0 + off) = some 0) :
    MemoryMatches layout {} st := by
  intro i r region off bound
  simp only [Std.HashMap.getElem?_empty, Option.isSome_none, Bool.false_eq_true, ite_false,
    reduceCtorEq]
  exact ⟨cleared i r region off bound, fun _ impossible => False.elim impossible⟩

/-- The empty source trace requires only the cleared counter. The fixed
    invariant independently accounts for unused trace cells. -/
theorem veir_trace_matches_empty (capacity : Nat) (st : VeIRCore.State)
    (cleared : backingCell st .arena VeIR.traceCountSlot = some 0) :
    TraceMatches capacity #[] st := by
  exact ⟨Nat.zero_le _, cleared, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩

/-- The non-trapping finish wire decodes to the source observation once the
    result block has collected its return, snapshot and trace fields. -/
theorem veir_runtime_wire_decode (layout : MemoryLayout) (calls : List Invocation)
    (capacity : Nat) (mem : Memory) (st : VeIRCore.State)
    (returns : Array UInt64) (tr : Array RuntimeEvent) (source : Array MemEvent)
    (traceWords : List UInt64) (returnSize : returns.size = calls.length)
    (capacityBound : capacity < 2^64) (traceSize : traceWords.length = 3 * capacity)
    (words : ∀ i < traceWords.length, backingCell st .trace i = traceWords[i]?)
    (trace : TraceMatches capacity tr st) (tags : TraceTags calls tr source) :
    decodeWire layout calls capacity (runtimeWire 0 returns layout mem tr.size traceWords) =
      .ok (false, returns, expectedSnapshot layout mem, source) :=
  veir_decodeWire_of_matches _ _ _ _ _ _ _ _
    (veir_runtime_wire_matches layout calls capacity mem st returns tr source traceWords false
      returnSize capacityBound traceSize words trace tags)

end Silmaril.Proofs.Machine.BNIL.VeIRSound
