module

public import Silmaril.Proofs.Machine.BNIL.VeIRRuntimeHeader
import all Silmaril.Proofs.Machine.BNIL.VeIRRuntimeBase
import all Silmaril.Proofs.Machine.BNIL.VeIRRuntimeHeader
import all Silmaril.Proofs.Machine.BNIL.VeIRSimulation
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

/-- A typed annotation of one actual entry instruction. `size` and `index`
    record mathematical element counts, and `offsetRef` distinguishes the
    two GEP forms used by `VeIR.gepOp`. -/
inductive EntryAction where
  | allocate (name : String) (buffer : Buffer) (elem : Element) (count : Ref) (size : Nat)
  | pointer (name base : String) (buffer : Buffer) (elem : Element) (index : Nat) (offsetRef : Option Ref)
  | zeroByte (name : String) (buffer : Buffer) (index : Nat) (zero : Ref)

def EntryAction.instruction : EntryAction → Instruction
  | .allocate name buf elem count _ => .bind name (.alloca buf elem count)
  | .pointer name base _ elem n none => .bind name (.gepConst elem (VeIR.ptrRef base) n)
  | .pointer name base _ elem _ (some r) => .bind name (.gepDyn elem (VeIR.ptrRef base) r)
  | .zeroByte ptr _ _ z => .store .i8 z (VeIR.ptrRef ptr)

def EntryAction.defines : EntryAction → Option (String × Pointer)
  | .allocate name buf .. => some (name, ⟨buf, 0⟩)
  | .pointer name _ buf _ n _ => some (name, ⟨buf, (n : Int)⟩)
  | .zeroByte .. => none

def EntryAction.allocates : EntryAction → Option (Buffer × Element × Nat)
  | .allocate _ buf elem _ size => some (buf, elem, size)
  | _ => none

def EntryAction.zeros : EntryAction → Option (Buffer × Nat)
  | .zeroByte _ buf n _ => some (buf, n)
  | _ => none

/-- An integer reference resolved by the public hoisted constant prefix.
    Only the actual operands of the emitted entry need these witnesses. -/
def EntryConstant (setup : VeIR.Output) (ref : Ref) (w : Width) (word : UInt64) : Prop :=
  ref.ty = .int w ∧ ∃ v, Instruction.bind ref.name (.const w v) ∈ setup.constantDecls.toList ∧ mask w.bits v = word

private theorem EntryConstant.read {setup : VeIR.Output} {st : VeIRCore.State} {r : Ref} {w : Width} {v : UInt64}
    (h : EntryConstant setup r w v) (live : ConstantsLive setup st) : st.integer w r = .ok v := by
  obtain ⟨typed, raw, found, word⟩ := h
  have got := live r.name w raw found
  cases r
  cases typed
  simpa only [word] using got

/-- Static dependency checks for an entry instruction. The earlier actions
    provide its pointer operands and allocation type. Global SSA uniqueness
    supplies the name freshness checks. -/
def EntryAction.ready (setup : VeIR.Output) (earlier : List EntryAction) (act : EntryAction) : Prop :=
  let unique := fun (name : String) =>
    (∀ w v, Instruction.bind name (.const w v) ∈ setup.constantDecls.toList → False) ∧
    ∀ prior ∈ earlier, ∀ p, prior.defines ≠ some (name, p)
  let existsPtr := fun (name : String) (p : Pointer) => ∃ prior ∈ earlier, prior.defines = some (name, p)
  let existsAlloc := fun (b : Buffer) (e : Element) (size : Nat) =>
    ∃ prior ∈ earlier, prior.allocates = some (b, e, size)
  match act with
  | .allocate name b _ count size => unique name ∧ size < 2^64 ∧ EntryConstant setup count w64 size.toUInt64 ∧
      ∀ prior ∈ earlier, ∀ e n, prior.allocates ≠ some (b, e, n)
  | .pointer name base b elem index offset => unique name ∧ existsPtr base ⟨b, 0⟩ ∧
      (∃ size, existsAlloc b elem size) ∧ match offset with
      | none => index < 2^31
      | some ref => index < 2^63 ∧ EntryConstant setup ref w64 index.toUInt64
  | .zeroByte name b index zero => existsPtr name ⟨b, (index : Int)⟩ ∧ EntryConstant setup zero w8 0 ∧
      ∃ size, existsAlloc b .i8 size ∧ index < size

/-- Static prefix invariant used to replay entry instructions. A recorded
    shape fixes the allocation's type and size, and any recorded zero is
    present in its backing cell. -/
private structure EntryPrefix (setup : VeIR.Output) (past : List EntryAction) (st : VeIRCore.State) : Prop where
  live : ConstantsLive setup st
  pointers : ∀ act ∈ past, ∀ name ptr, act.defines = some (name, ptr) → st.values[name]? = some (.ptr ptr)
  pointerDomain : ∀ name ptr, st.values[name]? = some (.ptr ptr) →
    ∃ act ∈ past, act.defines = some (name, ptr)
  allocated : ∀ act ∈ past, ∀ b e n, act.allocates = some (b, e, n) →
    ∃ a : Allocation, st.memory[b]? = some a ∧ a.elem = e ∧ a.size = n
  domain : ∀ b, (st.memory[b]?).isSome = true → ∃ act ∈ past, ∃ e n, act.allocates = some (b, e, n)
  cleared : ∀ act ∈ past, ∀ b i, act.zeros = some (b, i) → backingCell st b i = some 0

private theorem insert_pointer_live (setup : VeIR.Output) (st next : VeIRCore.State) (name : String) (ptr : Pointer)
    (values : next.values = st.values.insert name (.ptr ptr))
    (live : ConstantsLive setup st)
    (fresh : ∀ w v, Instruction.bind name (.const w v) ∈ setup.constantDecls.toList → False) :
    ConstantsLive setup next := by
  intro key w v decl
  have different : name ≠ key := fun h => fresh w v (by rwa [h])
  simpa only [VeIRCore.State.integer, VeIRCore.State.lookup, values,
    Std.HashMap.getElem?_insert, beq_eq_false_iff_ne.mpr different, Bool.false_eq_true, ite_false] using live key w v decl

private theorem prior_pointer (st next : VeIRCore.State) (name : String) (ptr : Pointer)
    (inserted : next.values = st.values.insert name (.ptr ptr)) (key : String) (different : name ≠ key) :
    next.values[key]? = st.values[key]? := by
  simp [inserted, Std.HashMap.getElem?_insert, different]

private theorem clearMemoryCell (st : VeIRCore.State) (r ptr : Ref) (b : Buffer) (i : Nat) (a : Allocation)
    (readZero : st.integer w8 r = .ok 0) (ptrAt : st.pointer ptr = .ok ⟨b, (i : Int)⟩)
    (allocated : st.memory[b]? = some a) (elem : a.elem = .i8) (bound : i < a.size) :
    execInstruction st (.store .i8 r ptr) =
      .ok {st with memory := st.memory.insert b {a with cells := a.cells.insert i 0}} := by
  have checked : checkedAccess st ⟨b, (i : Int)⟩ .i8 = .ok a := by
    simp [checkedAccess, allocation, allocated, elem, bound, bind, Except.bind, pure, Except.pure]
  rw [execInstruction]
  change (do
    let v ← st.integer w8 r
    let p ← st.pointer ptr
    let cell ← checkedAccess st p .i8
    pure {st with memory := st.memory.insert p.buffer {cell with cells := cell.cells.insert p.offset.toNat v}}) = _
  simp only [readZero, ptrAt, bind, Except.bind, checked]
  rfl

private theorem entryAction_run {setup : VeIR.Output} {past : List EntryAction} {st : VeIRCore.State}
    (known : EntryPrefix setup past st) (act : EntryAction) (ready : act.ready setup past) :
    ∃ next, execInstruction st act.instruction = .ok next ∧ EntryPrefix setup (past ++ [act]) next := by
  cases act with
  | allocate name buffer elem count size =>
    obtain ⟨⟨constantNames, pointerNames⟩, fits, literal, notAllocated⟩ := ready
    have available : st.memory.contains buffer = false := by
      cases occupied : st.memory.contains buffer with
      | false => rfl
      | true =>
        have allocated : (st.memory[buffer]?).isSome = true :=
          Std.HashMap.contains_eq_isSome_getElem?.symm.trans occupied
        obtain ⟨prior, mem, ty, n, location⟩ := known.domain buffer allocated
        exact (notAllocated prior mem ty n location).elim
    let newAlloc : Allocation := ⟨elem, size, {}⟩
    let next : VeIRCore.State := ⟨st.values.insert name (.ptr ⟨buffer, 0⟩), st.memory.insert buffer newAlloc⟩
    have countRead := literal.read known.live
    have sized := veir_toNat_of_lt fits
    have ran : execInstruction st (.allocate name buffer elem count size : EntryAction).instruction = .ok next := by
      simp [EntryAction.instruction, execInstruction, evalOp, countRead, available, sized,
        next, newAlloc, bind, Except.bind, pure, Except.pure]
    refine ⟨next, ran, ⟨insert_pointer_live setup st next name _ rfl known.live constantNames,
      ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro action mem key ptr eq
      rcases List.mem_append.mp mem with before | current
      · have fresh : name ≠ key := fun e => pointerNames action before ptr (by rwa [e])
        exact (prior_pointer st next name _ rfl key fresh).trans (known.pointers action before key ptr eq)
      · have same := List.mem_singleton.mp current
        subst action
        cases Option.some.inj eq
        simp [next]
    · intro key ptr placed
      by_cases same : name = key
      · subst key
        have ptrEq : ptr = ⟨buffer, 0⟩ := by
          simpa [next, eq_comm] using placed
        exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), by cases ptrEq; rfl⟩
      · have previous : st.values[key]? = some (.ptr ptr) := by
          simpa [next, Std.HashMap.getElem?_insert, same] using placed
        obtain ⟨old, mem, hd⟩ := known.pointerDomain key ptr previous
        exact ⟨old, List.mem_append_left _ mem, hd⟩
    · intro action mem b e n eq
      rcases List.mem_append.mp mem with before | current
      · have fresh : buffer ≠ b := fun h => notAllocated action before e n (by rwa [h])
        obtain ⟨a, placed, kind, len⟩ := known.allocated action before b e n eq
        exact ⟨a, by simpa [next, Std.HashMap.getElem?_insert, fresh] using placed, kind, len⟩
      · have same := List.mem_singleton.mp current
        subst action
        cases Option.some.inj eq
        exact ⟨newAlloc, by simp [next], rfl, rfl⟩
    · intro b existsCell
      by_cases eq : buffer = b
      · subst b
        exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), elem, size, rfl⟩
      · have already : (st.memory[b]?).isSome = true := by
          simpa [next, Std.HashMap.getElem?_insert, eq] using existsCell
        obtain ⟨action, mem, e, n, h⟩ := known.domain b already
        exact ⟨action, List.mem_append_left _ mem, e, n, h⟩
    · intro action mem b i eq
      rcases List.mem_append.mp mem with before | current
      · have old := known.cleared action before b i eq
        have fresh : buffer ≠ b := by
          intro h
          subst b
          have missing : st.memory[buffer]? = none := Std.HashMap.getElem?_eq_none_of_contains_eq_false available
          simp [backingCell, missing] at old
        simpa only [backingCell, next, Std.HashMap.getElem?_insert, beq_eq_false_iff_ne.mpr fresh,
          Bool.false_eq_true, ite_false] using old
      · have same := List.mem_singleton.mp current
        subst action
        cases eq
  | pointer name base buffer elem index offset =>
    obtain ⟨⟨constantNames, pointerNames⟩, ⟨action, member, definition⟩, ⟨size, alloc, existsAlloc, shape⟩, offsetOk⟩ := ready
    have baseRead := runtime_pointer st base _ (known.pointers action member base _ definition)
    obtain ⟨a, placed, typed, len⟩ := known.allocated alloc existsAlloc buffer elem size shape
    let next : VeIRCore.State := {st with values := st.values.insert name (.ptr ⟨buffer, (index : Int)⟩)}
    have ran : execInstruction st (.pointer name base buffer elem index offset : EntryAction).instruction = .ok next := by
      cases offset with
      | none =>
        have fits : index < 2^31 := offsetOk
        have result : evalOp st (.gepConst elem (VeIR.ptrRef base) index) = .ok (.ptr ⟨buffer, (index : Int)⟩, st) := by
          simp [evalOp, fits, baseRead, allocation, placed, typed, bind, Except.bind, pure, Except.pure]
        simp [EntryAction.instruction, execInstruction, result, next, bind, Except.bind, pure, Except.pure]
      | some operand =>
        obtain ⟨fits, literal⟩ := offsetOk
        have exactIndex := veir_toNat_of_lt (show index < 2^64 by omega)
        have result := veir_gep_backingCell st elem (VeIR.ptrRef base) operand buffer 0 index.toUInt64 a baseRead
          (literal.read known.live) (by rwa [exactIndex]) placed typed
        rw [exactIndex, Nat.zero_add] at result
        simp [EntryAction.instruction, execInstruction, result, next, bind, Except.bind, pure, Except.pure]
    refine ⟨next, ran, ⟨insert_pointer_live setup st next _ _ rfl known.live constantNames,
      ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro action' mem key ptr eq
      rcases List.mem_append.mp mem with before | current
      · have fresh : name ≠ key := fun h => pointerNames action' before ptr (by rwa [h])
        exact (prior_pointer st next name _ rfl key fresh).trans (known.pointers action' before key ptr eq)
      · have same := List.mem_singleton.mp current
        subst action'
        cases Option.some.inj eq
        simp [next]
    · intro key ptr placed
      by_cases same : name = key
      · subst key
        have ptrEq : ptr = ⟨buffer, (index : Int)⟩ := by
          simpa [next, eq_comm] using placed
        exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), by cases ptrEq; rfl⟩
      · have previous : st.values[key]? = some (.ptr ptr) := by
          simpa [next, Std.HashMap.getElem?_insert, same] using placed
        obtain ⟨old, mem, hd⟩ := known.pointerDomain key ptr previous
        exact ⟨old, List.mem_append_left _ mem, hd⟩
    · intro action' mem b e n eq
      rcases List.mem_append.mp mem with before | current
      · exact known.allocated action' before b e n eq
      · have same := List.mem_singleton.mp current
        subst action'
        cases eq
    · intro b existing
      obtain ⟨action', mem, e, n, h⟩ := known.domain b existing
      exact ⟨action', List.mem_append_left _ mem, e, n, h⟩
    · intro action' mem b i eq
      rcases List.mem_append.mp mem with before | current
      · exact known.cleared action' before b i eq
      · have same := List.mem_singleton.mp current
        subst action'
        cases eq
  | zeroByte ptr buffer index zero =>
    obtain ⟨⟨action, mem, assigned⟩, literal, size, ⟨alloc, amem, shape⟩, bound⟩ := ready
    have ptrRead := runtime_pointer st ptr _ (known.pointers action mem ptr _ assigned)
    obtain ⟨a, placed, typed, len⟩ := known.allocated alloc amem buffer .i8 size shape
    let changed : Allocation := {a with cells := a.cells.insert index 0}
    let next : VeIRCore.State := {st with memory := st.memory.insert buffer changed}
    have ran : execInstruction st (.zeroByte ptr buffer index zero : EntryAction).instruction = .ok next :=
      clearMemoryCell st zero (VeIR.ptrRef ptr) buffer index a (literal.read known.live) ptrRead placed typed (len ▸ bound)
    refine ⟨next, ran, ⟨constantsLive_of_equal_values known.live rfl, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro action' mem key p eq
      rcases List.mem_append.mp mem with before | current
      · exact known.pointers action' before key p eq
      · have same := List.mem_singleton.mp current
        subst action'
        cases eq
    · intro name pointer found
      obtain ⟨old, existsOld, assignedOld⟩ := known.pointerDomain name pointer found
      exact ⟨old, List.mem_append_left _ existsOld, assignedOld⟩
    · intro action' mem b e n eq
      rcases List.mem_append.mp mem with before | current
      · obtain ⟨old, whereOld, isElem, isSize⟩ := known.allocated action' before b e n eq
        by_cases same : buffer = b
        · subst b
          rw [placed] at whereOld
          cases Option.some.inj whereOld
          exact ⟨changed, by simp [next], isElem, isSize⟩
        · exact ⟨old, by simpa [next, Std.HashMap.getElem?_insert, same] using whereOld, isElem, isSize⟩
      · have same := List.mem_singleton.mp current
        subst action'
        cases eq
    · intro b present
      have already : (st.memory[b]?).isSome = true := by
        by_cases same : buffer = b
        · subst b; simp [placed]
        · simpa [next, Std.HashMap.getElem?_insert, same] using present
      obtain ⟨action', before, e, n, eq⟩ := known.domain b already
      exact ⟨action', List.mem_append_left _ before, e, n, eq⟩
    · intro action' mem b i eq
      have zeroNow : backingCell next buffer index = some 0 := by simp [next, changed, backingCell]
      rcases List.mem_append.mp mem with before | current
      · have old := known.cleared action' before b i eq
        by_cases same : buffer = b
        · subst b
          by_cases sameIndex : index = i
          · simpa only [sameIndex] using zeroNow
          · simpa [next, changed, backingCell, placed, Std.HashMap.getElem?_insert, sameIndex] using old
        · simpa [next, backingCell, Std.HashMap.getElem?_insert, same] using old
      · have same := List.mem_singleton.mp current
        subst action'
        cases Option.some.inj eq
        exact zeroNow

private theorem entryActions_fold (setup : VeIR.Output) (past actions : List EntryAction)
    (st : VeIRCore.State) (prefixState : EntryPrefix setup past st)
    (ready : ∀ pre act rest, actions = pre ++ act :: rest → act.ready setup (past ++ pre)) :
    ∃ next, (actions.map EntryAction.instruction).foldlM execInstruction st = .ok next ∧
      EntryPrefix setup (past ++ actions) next := by
  induction actions generalizing past st with
  | nil => exact ⟨st, rfl, by simpa using prefixState⟩
  | cons act rest ih =>
    have needs := ready [] act rest rfl
    obtain ⟨after, ran, enlarged⟩ := entryAction_run prefixState act (by simpa using needs)
    have suffix : ∀ pre other tail, rest = pre ++ other :: tail → other.ready setup ((past ++ [act]) ++ pre) := by
      intro pre other tail ordered
      simpa only [List.append_assoc, List.singleton_append] using ready (act :: pre) other tail (by simp [ordered])
    obtain ⟨next, tailRan, good⟩ := ih (past ++ [act]) after enlarged suffix
    refine ⟨next, ?_, by simpa only [List.append_assoc, List.singleton_append] using good⟩
    simpa only [List.map_cons, List.foldlM_cons, ran, bind, Except.bind] using tailRan

private theorem initialEntryPrefix (setup : VeIR.Output) (s : VeIRCore.State)
    (empty : s.memory = {}) (live : ConstantsLive setup s)
    (noPointer : ∀ (name : String) (p : Pointer), s.values[name]? ≠ some (Value.ptr p)) : EntryPrefix setup [] s :=
  ⟨live, by simp, fun n p h => (noPointer n p h).elim, by simp, by simp [empty], by simp⟩

/-- The normalized actions before the arena-zeroing suffix of the `entry`
    block. These predicates require the concrete named pointers, all
    allocation shapes, and complete coverage of the byte-zeroing stores. -/
def EntryHasPointer (actions : List EntryAction) (name : String) (ptr : Pointer) : Prop :=
  ∃ act ∈ actions, act.defines = some (name, ptr)

def EntryHasAllocation (actions : List EntryAction) (buffer : Buffer) (elem : Element) (size : Nat) : Prop :=
  ∃ act ∈ actions, act.allocates = some (buffer, elem, size)

def EntryHasZero (actions : List EntryAction) (buffer : Buffer) (index : Nat) : Prop :=
  ∃ act ∈ actions, act.zeros = some (buffer, index)

structure EntryLayoutPlan (layout : MemoryLayout) (slots firstLocalSlot capacity : Nat)
    (actions : List EntryAction) : Prop where
  arenaPtr : EntryHasPointer actions "%arena" ⟨.arena, 0⟩
  arena : EntryHasAllocation actions .arena .i64 slots
  slotPtrs : ∀ i < slots, EntryHasPointer actions s!"%slot{i}" ⟨.arena, (i : Int)⟩
  localInitPtr : EntryHasPointer actions "%local_init" ⟨.localInit, 0⟩
  localInit : EntryHasAllocation actions .localInit .i8 slots
  localSlots : ∀ i, firstLocalSlot ≤ i → i < slots → EntryHasPointer actions s!"%slot_init{i}" ⟨.localInit, (i : Int)⟩
  tracePtr : EntryHasPointer actions "%trace" ⟨.trace, 0⟩
  trace : EntryHasAllocation actions .trace .i64 (max 1 (capacity * 3))
  byteInitPtr : EntryHasPointer actions "%byte_init" ⟨.byteInit, 0⟩
  byteInit : EntryHasAllocation actions .byteInit .i8 (max 1 layout.totalSize)
  byteFlags : ∀ i < layout.totalSize, EntryHasZero actions .byteInit i
  regions : ∀ (i : Nat) (r : MemRegion), layout.regions[i]? = some r →
    EntryHasPointer actions s!"%r{i}" ⟨.region i, 0⟩ ∧ EntryHasAllocation actions (.region i) .i8 r.size ∧
    ∀ off < r.size, EntryHasZero actions (.region i) off

/-- Syntactic evidence for the assembled entry block and its two clearing
    blocks. The instruction equality uses the actual hoisted declarations,
    the concrete GEP forms, the byte stores and the arena store suffix. -/
structure RuntimeHeaderCode (setup : VeIR.Output) (layout : MemoryLayout) (slots firstLocalSlot capacity : Nat)
    (entry : VeIRCore.Block) (clear : ClearCode) : Prop where
  constantForms : ∀ instr ∈ setup.constantDecls.toList, ∃ n w v, instr = .bind n (.const w v)
  uniqueConstants : (setup.constantDecls.toList.flatMap instructionDefinitions).Nodup
  prefixPlan : ∃ actions : List EntryAction,
    entry.body.toList = setup.constantDecls.toList ++ actions.map EntryAction.instruction ++
      (List.range slots).map (fun i => .store .i64 clear.zero (VeIR.ptrRef s!"%slot{i}")) ∧
    (∀ pre act rest, actions = pre ++ act :: rest → act.ready setup pre) ∧
    EntryLayoutPlan layout slots firstLocalSlot capacity actions ∧
    ∀ act ∈ actions, ∀ name p, act.defines = some (name, p) → name ∉ clear.writes
  constantStable : ∀ n w v, Instruction.bind n (.const w v) ∈ setup.constantDecls.toList → n ∉ clear.writes
  zero : EntryConstant setup clear.zero w64 0
  one : EntryConstant setup clear.one w64 1
  count : EntryConstant setup clear.size w64 (capacity * 3).toUInt64
  edge : entry.term = .br ⟨"clear", [clear.zero]⟩
  testFresh : clear.testName ≠ "%clearIndex"
  ptrFresh : clear.ptrName ≠ "%clearIndex"
  controls : ∀ n ∈ [clear.size.name, clear.zero.name, clear.one.name, "%trace"], n ∉ clear.writes

private theorem EntryPrefix.pointerFrom {setup : VeIR.Output} {actions : List EntryAction} {st : VeIRCore.State}
    (h : EntryPrefix setup actions st) {name : String} {p : Pointer} (member : EntryHasPointer actions name p) :
    st.values[name]? = some (.ptr p) := by
  obtain ⟨act, mem, assigned⟩ := member
  exact h.pointers act mem name p assigned

private theorem EntryPrefix.allocationFrom {setup : VeIR.Output} {actions : List EntryAction} {st : VeIRCore.State}
    (h : EntryPrefix setup actions st) {b : Buffer} {elem : Element} {size : Nat}
    (member : EntryHasAllocation actions b elem size) :
    ∃ a : Allocation, st.memory[b]? = some a ∧ a.elem = elem ∧ a.size = size := by
  obtain ⟨act, mem, allocated⟩ := member
  exact h.allocated act mem b elem size allocated

private theorem EntryPrefix.zeroFrom {setup : VeIR.Output} {actions : List EntryAction} {st : VeIRCore.State}
    (h : EntryPrefix setup actions st) {b : Buffer} {index : Nat} (member : EntryHasZero actions b index) :
    backingCell st b index = some 0 := by
  obtain ⟨act, mem, stored⟩ := member
  exact h.cleared act mem b index stored

private theorem entryLayout_realized {setup : VeIR.Output} {layout : MemoryLayout} {slots firstLocalSlot capacity : Nat}
    {actions : List EntryAction} {before after : VeIRCore.State} {arena : Allocation}
    (plan : EntryLayoutPlan layout slots firstLocalSlot capacity actions) (known : EntryPrefix setup actions before)
    (ptrs : ∀ (name : String) (p : Pointer), before.values[name]? = some (Value.ptr p) → after.values[name]? = some (Value.ptr p))
    (heap : ∀ b : Buffer, b ≠ .arena → after.memory[b]? = before.memory[b]?)
    (arenaAt : after.memory[Buffer.arena]? = some arena) (elem : arena.elem = .i64) (size : arena.size = slots)
    (arenaZero : ∀ i < slots, arena.cells[i]? = some 0) : RuntimeEntryState layout slots firstLocalSlot capacity after := by
  have zero (b : Buffer) (index : Nat) (other : b ≠ .arena) (member : EntryHasZero actions b index) :
      backingCell after b index = some 0 := by
    simpa only [backingCell, heap b other] using known.zeroFrom member
  refine ⟨ptrs _ _ (known.pointerFrom plan.arenaPtr),
    ⟨arena, arenaAt, elem, size, fun i hi => ⟨ptrs _ _ (known.pointerFrom (plan.slotPtrs i hi)), arenaZero i hi⟩⟩,
    ptrs _ _ (known.pointerFrom plan.localInitPtr), ?_,
    fun i lo hi => ptrs _ _ (known.pointerFrom (plan.localSlots i lo hi)),
    ptrs _ _ (known.pointerFrom plan.tracePtr), ?_, ptrs _ _ (known.pointerFrom plan.byteInitPtr), ?_, ?_⟩
  · rw [heap .localInit (by decide)]
    exact known.allocationFrom plan.localInit
  · rw [heap .trace (by decide)]
    exact known.allocationFrom plan.trace
  · obtain ⟨flags, atFlags, kind, len⟩ := known.allocationFrom plan.byteInit
    have flagAt : after.memory[Buffer.byteInit]? = some flags := (heap .byteInit (by decide)).trans atFlags
    refine ⟨flags, flagAt, kind, len, fun i hi => ?_⟩
    simpa only [backingCell, flagAt, Option.bind_some] using zero .byteInit i (by decide) (plan.byteFlags i hi)
  · intro i r found
    obtain ⟨ptr, allocated, zeros⟩ := plan.regions i r found
    obtain ⟨data, atData, kind, len⟩ := known.allocationFrom allocated
    have dataAt : after.memory[Buffer.region i]? = some data := (heap (.region i) (by simp)).trans atData
    refine ⟨ptrs _ _ (known.pointerFrom ptr), data, dataAt, kind, len, fun off hi => ?_⟩
    simpa only [backingCell, dataAt, Option.bind_some] using zero (.region i) off (by simp) (zeros off hi)

/-- Execute the actual entry instruction sequence from empty state, pass its
    zero argument into `clear`, and finish at the declared start block.
    `RuntimeHeaderCode` records static instruction shape and dataflow only. -/
theorem veir_header_steps (setup : VeIR.Output) (layout : MemoryLayout) (slots firstLocalSlot capacity : Nat)
    (blocks : Blocks) (arity : Nat) (entry start : VeIRCore.Block) (clear : ClearCode)
    (code : RuntimeHeaderCode setup layout slots firstLocalSlot capacity entry clear)
    (guard : blocks["clear"]? = some clear.guard) (body : blocks["clearStep"]? = some clear.body)
    (destination : blocks[clear.start]? = some start) (args : start.args = [])
    (limit : capacity * 3 < 2^63) (room : VeIR.memoryResultSlot < slots) :
    ∃ fuel next, Steps blocks arity ⟨entry, 0, ({} : VeIRCore.State)⟩ fuel ⟨start, 0, next⟩ ∧
      ConstantsLive setup next ∧ RuntimeFixed setup layout slots firstLocalSlot capacity next ∧
      MemoryMatches layout {} next ∧ TraceMatches capacity #[] next ∧
      backingCell next .arena VeIR.trapSlot = some 0 ∧ ∀ i < slots, backingCell next .arena i = some 0 := by
  obtain ⟨actions, bytes, ordered, plan, noAlias⟩ := code.prefixPlan
  let declarations := setup.constantDecls.toList
  let instructions := actions.map EntryAction.instruction
  let initWords := (List.range slots).map (fun i => Instruction.store .i64 clear.zero (VeIR.ptrRef s!"%slot{i}"))
  have split : entry.body.toList = declarations ++ instructions ++ initWords := bytes
  have constantsHere : ∀ j instr, declarations[j]? = some instr → entry.body[0 + j]? = some instr := by
    intro j instr found
    rw [Nat.zero_add, ← Array.getElem?_toList, split, List.append_assoc,
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).1]
    exact found
  obtain ⟨withConstants, constants, noHeap, unchanged, assigned⟩ := entry_constants blocks arity entry declarations 0 {}
    code.constantForms code.uniqueConstants constantsHere
  have live : ConstantsLive setup withConstants := by
    intro name w word entered
    simp [VeIRCore.State.integer, VeIRCore.State.lookup, assigned name w word entered, Value.ty,
      bind, Except.bind, pure, Except.pure]
  have noPtr (name : String) (ptr : Pointer) : withConstants.values[name]? ≠ some (.ptr ptr) := by
    intro h
    by_cases d : name ∈ declarations.flatMap instructionDefinitions
    · obtain ⟨instr, instrMem, nameMem⟩ := List.mem_flatMap.mp d
      obtain ⟨n, w, v, rfl⟩ := code.constantForms instr instrMem
      rw [instructionDefinitions, List.mem_singleton] at nameMem
      subst name
      rw [assigned _ _ _ instrMem] at h
      cases h
    · rw [unchanged name d] at h
      simp at h
  obtain ⟨allocated, ran, known⟩ := entryActions_fold setup [] actions withConstants
    (initialEntryPrefix setup withConstants noHeap live noPtr) (by simpa using ordered)
  have known : EntryPrefix setup actions allocated := by simpa using known
  have initHere : ∀ j instr, instructions[j]? = some instr →
      entry.body[declarations.length + j]? = some instr := by
    intro j instr found
    rw [← Array.getElem?_toList, split, List.getElem?_append_left (by
      have h := (List.getElem?_eq_some_iff.mp found).1
      simp only [List.length_append]; omega), List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    exact found
  have allocateSteps := foldExec_steps blocks arity entry instructions declarations.length withConstants allocated initHere ran
  let base := declarations.length + instructions.length
  have zeroHere : ∀ j < slots, entry.body[base + j]? = some (.store .i64 clear.zero (VeIR.ptrRef s!"%slot{j}")) := by
    intro j bound
    rw [← Array.getElem?_toList, split, List.getElem?_append_right (by simp [base]),
      show base + j - (declarations ++ instructions).length = j by simp [base]]
    dsimp only [initWords]
    rw [List.getElem?_map, List.getElem?_range bound]
    rfl
  obtain ⟨arena, arenaAt, elem, size⟩ := known.allocationFrom plan.arena
  obtain ⟨zeroed, finalArena, writes, finalArenaAt, finalElem, finalSize, zeros, sameValues, sameHeap⟩ :=
    veir_header_arena_zero_steps blocks arity entry allocated arena base slots 0 clear.zero arenaAt elem size
      (Nat.zero_le _) (fun i impossible => (Nat.not_lt_zero i impossible).elim) (code.zero.read known.live)
      (fun i hi => known.pointerFrom (plan.slotPtrs i hi)) zeroHere
  have total : entry.body.size = base + slots := by
    have len := congrArg List.length split
    simpa only [Array.length_toList, List.length_append, List.length_map, List.length_range, initWords, base] using len
  let atClear : VeIRCore.State := {zeroed with values := zeroed.values.insert "%clearIndex" (.int w64 0)}
  have zeroedLive := constantsLive_of_equal_values known.live sameValues
  have transfer := veir_header_clear_transfer blocks arity entry clear zeroed clear.zero guard
    (code.zero.read zeroedLive) code.edge
  obtain ⟨moved, idx, _, transferFrame⟩ := transfer
  have transferredValues (name : String) (ne : name ≠ "%clearIndex") :
      atClear.values[name]? = zeroed.values[name]? := transferFrame name ne
  have clearedLive : ConstantsLive setup atClear := by
    intro n w v entered
    have stable := code.constantStable n w v entered
    have ne : n ≠ "%clearIndex" := fun h => stable (by simp [ClearCode.writes, h])
    simpa only [VeIRCore.State.integer, VeIRCore.State.lookup, transferredValues _ ne] using zeroedLive n w v entered
  have preserved (name : String) (p : Pointer) (atPtr : allocated.values[name]? = some (.ptr p)) :
      atClear.values[name]? = some (.ptr p) := by
    obtain ⟨act, mem, named⟩ := known.pointerDomain name p atPtr
    have ne : name ≠ "%clearIndex" := fun h => noAlias act mem name p named (by simp [ClearCode.writes, h])
    exact (transferredValues name ne).trans (by simpa only [sameValues] using atPtr)
  have pointerStable (name : String) (p : Pointer) (atPtr : atClear.values[name]? = some (.ptr p)) :
      name ∉ clear.writes := by
    have ne : name ≠ "%clearIndex" := by
      intro h
      subst name
      simp [atClear] at atPtr
    have atOld : allocated.values[name]? = some (.ptr p) := by
      rw [transferredValues name ne, sameValues] at atPtr
      exact atPtr
    obtain ⟨act, mem, named⟩ := known.pointerDomain name p atOld
    exact noAlias act mem name p named
  have facts := entryLayout_realized plan known preserved sameHeap finalArenaAt finalElem finalSize zeros
  obtain ⟨fuel, next, executed, hl, hf, hm, ht, hz, allZeros⟩ :=
    veir_header_clear_steps setup layout slots firstLocalSlot capacity blocks arity clear start atClear facts clearedLive
      guard body destination args limit room code.testFresh code.ptrFresh code.controls code.constantStable pointerStable
      idx (code.count.read clearedLive) (code.zero.read clearedLive) (code.one.read clearedLive)
  have stem := constants.trans (by simpa only [Nat.zero_add] using allocateSteps)
  rw [Nat.add_zero, ← total, Nat.sub_zero] at writes
  have rest := writes.trans (.next moved executed)
  exact ⟨_, next, stem.trans rest, hl, hf, hm, ht, hz, allZeros⟩

end Silmaril.Proofs.Machine.BNIL.VeIRSound
