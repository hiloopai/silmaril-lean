module

public import Silmaril.Proofs.Machine.BNIL.VeIRRuntimeTrace
import all Silmaril.Proofs.Machine.BNIL.VeIRRuntimeEntry
import all Silmaril.Proofs.Machine.BNIL.VeIRRuntimeBase
import all Silmaril.Proofs.Machine.BNIL.VeIRRuntimeLoop
import all Silmaril.Proofs.Machine.BNIL.VeIRRuntimeRegions
import all Silmaril.Proofs.Machine.BNIL.VeIRRuntimeTrace

@[expose] public section

namespace Silmaril.Proofs.Machine.BNIL.VeIRSound

open Silmaril.Machine.BNIL VeIRCore

/-- References in the successful prefix of `writeTrace`, before the three
    record-field stores and count update. -/
structure TracePreambleCode where
  names : Fin 8 → String
  count : Ref
  zero : Ref
  eight : Ref
  nine : Ref
  three : Ref

def TracePreambleCode.body (c : TracePreambleCode) : Array Instruction :=
  let n := c.names
  let op := VeIR.intRef "%op"
  #[.bind (n 0) (.icmp .ne w64 op c.zero),
    .bind (n 1) (.select (VeIR.intRef (n 0) w1) (VeIR.intRef "%data") (VeIR.intRef "%accum") w64),
    .store .i64 (VeIR.intRef (n 1)) (VeIR.ptrRef s!"%slot{VeIR.memoryResultSlot}"),
    .bind (n 2) (.load .i64 (VeIR.ptrRef s!"%slot{VeIR.invocationSlot}")),
    .bind (n 3) (.binop .shl w64 (VeIR.intRef (n 2)) c.nine),
    .bind (n 4) (.binop .shl w64 op c.eight),
    .bind (n 5) (.binop .or w64 (VeIR.intRef (n 4)) widthRef),
    .bind (n 6) (.binop .or w64 (VeIR.intRef (n 3)) (VeIR.intRef (n 5))),
    .bind (n 7) (.binop .mul w64 c.count c.three)]

private theorem preamble_shift (value amount : UInt64) (small : amount.toNat < 64) :
    evalBin .shl w64 value amount = .ok (value <<< amount) := by
  simp [evalBin, BinOp.isShift, show w64.bits = 64 by rfl, Nat.not_le_of_lt small, runtime_mask64]

private theorem preamble_ne (op : MemOp) : evalPred .ne w64 op.code 0 = (op == .store) := by
  cases op <;> decide

set_option maxHeartbeats 1400000 in
/-- Select and store the access result, then prepare the record header and
    its flat trace index. The only heap edit is the memory-result arena word. -/
theorem veir_trace_preamble_steps (blocks : Blocks) (arity : Nat) (block : VeIRCore.Block) (c : TracePreambleCode)
    (setup : VeIR.Output) (layout : MemoryLayout) (slots firstLocalSlot capacity : Nat)
    (st : VeIRCore.State) (tr : Array RuntimeEvent) (op : MemOp) (addr data accum inv : UInt64) (width : Nat)
    (code : ∀ j < c.body.size, block.body[j]? = c.body[j]?)
    (fixed : RuntimeFixed setup layout slots firstLocalSlot capacity st)
    (room : VeIR.memoryResultSlot < slots) (invRoom : VeIR.invocationSlot < slots)
    (invAt : backingCell st .arena VeIR.invocationSlot = some inv)
    (trace : TraceMatches capacity tr st)
    (distinct : Function.Injective c.names)
    (fresh : ∀ j ref, ref ∈ [c.count, c.zero, c.eight, c.nine, c.three, VeIR.intRef "%op", widthRef,
      VeIR.intRef "%data", VeIR.intRef "%accum"] → c.names j ≠ ref.name)
    (pointers : ∀ name, RuntimePointerName name → ∀ j, c.names j ≠ name)
    (zero : st.integer w64 c.zero = .ok 0) (eight : st.integer w64 c.eight = .ok 8)
    (nine : st.integer w64 c.nine = .ok 9) (three : st.integer w64 c.three = .ok 3)
    (count : st.integer w64 c.count = .ok tr.size.toUInt64)
    (opRead : st.integer w64 (VeIR.intRef "%op") = .ok op.code)
    (widthRead : st.integer w64 widthRef = .ok width.toUInt64)
    (dataRead : st.integer w64 (VeIR.intRef "%data") = .ok data)
    (accumRead : st.integer w64 (VeIR.intRef "%accum") = .ok accum) :
    let event : RuntimeEvent := ⟨inv, op, addr, width, if op == .store then data else accum⟩
    ∃ next, Steps blocks arity ⟨block, 0, st⟩ 9 ⟨block, 9, next⟩ ∧
      next.integer w64 (VeIR.intRef (c.names 1)) = .ok event.value ∧
      next.integer w64 (VeIR.intRef (c.names 6)) = .ok event.header ∧
      next.integer w64 (VeIR.intRef (c.names 7)) = .ok (3*tr.size).toUInt64 ∧
      RuntimeFixed setup layout slots firstLocalSlot capacity next ∧ TraceMatches capacity tr next ∧
      (∀ (b : Buffer) i, backingCell next b i =
        if b = .arena ∧ i = VeIR.memoryResultSlot then some event.value else backingCell st b i) ∧
      ∀ key, (∀ j, c.names j ≠ key) → next.values[key]? = st.values[key]? := by
  let n := c.names
  let yes := op == .store
  let val := if yes then data else accum
  let ev : RuntimeEvent := ⟨inv, op, addr, width, val⟩
  let s₁ := writeInt st (n 0) w1 (truth yes)
  let s₂ := writeInt s₁ (n 1) w64 val
  have freshName (i : Fin 8) (ref : Ref) (h : ref ∈ [c.count, c.zero, c.eight, c.nine, c.three,
      VeIR.intRef "%op", widthRef, VeIR.intRef "%data", VeIR.intRef "%accum"]) : n i ≠ ref.name := fresh i ref h
  have first : execInstruction st (.bind (n 0) (.icmp .ne w64 (VeIR.intRef "%op") c.zero)) = .ok s₁ := by
    have h := execCmp64 .ne opRead zero (name := n 0)
    rw [preamble_ne] at h
    exact h
  have test : s₁.integer w1 (VeIR.intRef (n 0) w1) = .ok (truth yes) := integer_insert st w1 (VeIR.intRef (n 0) w1) _ rfl
  have data₁ : s₁.integer w64 (VeIR.intRef "%data") = .ok data := (integer_insert_other st _ _ _ _ (freshName 0 (VeIR.intRef "%data") (by simp))).trans dataRead
  have accum₁ : s₁.integer w64 (VeIR.intRef "%accum") = .ok accum := (integer_insert_other st _ _ _ _ (freshName 0 (VeIR.intRef "%accum") (by simp))).trans accumRead
  have select : execInstruction s₁ (.bind (n 1) (.select (VeIR.intRef (n 0) w1)
      (VeIR.intRef "%data") (VeIR.intRef "%accum") w64)) = .ok s₂ := by
    cases h : yes <;> simp [execInstruction, evalOp, test, data₁, accum₁, h, truth, s₂, val, bind, Except.bind, pure, Except.pure]
  have frame₂ (key : String) (ne : n 0 ≠ key ∧ n 1 ≠ key) : s₂.values[key]? = st.values[key]? := by
    simp [s₂, s₁, Std.HashMap.getElem?_insert, ne.1, ne.2]
  have ptrs₂ (key : String) (known : RuntimePointerName key) : s₂.values[key]? = st.values[key]? :=
    frame₂ key ⟨pointers key known 0, pointers key known 1⟩
  have fixed₂ := runtime_fixed_values fixed ptrs₂ rfl
  have selected : s₂.integer w64 (VeIR.intRef (n 1)) = .ok val := integer_insert s₁ w64 (VeIR.intRef (n 1)) _ rfl
  obtain ⟨s, store, sameValues, fixed₃, cells⟩ := veir_runtime_write_slot fixed₂ VeIR.memoryResultSlot room _ _ selected
  have invocation : backingCell s .arena VeIR.invocationSlot = some inv := by
    rw [cells]
    change (if Buffer.arena = .arena ∧ VeIR.invocationSlot = VeIR.memoryResultSlot then some val else backingCell st .arena VeIR.invocationSlot) = some inv
    simpa only [true_and, show VeIR.invocationSlot ≠ VeIR.memoryResultSlot by decide, ite_false] using invAt
  let results (i : Fin 6) : UInt64 :=
    match i.val with
    | 0 => inv
    | 1 => inv <<< 9
    | 2 => op.code <<< 8
    | 3 => (op.code <<< 8) ||| width.toUInt64
    | 4 => ev.header
    | _ => (3*tr.size).toUInt64
  let name (i : Fin 6) : String := n ⟨i.val + 2, by omega⟩
  let d (k : Nat) : List (String × Value) := ((List.finRange 6).take k).map fun j => (name j, .int w64 (results j))
  let t (k : Nat) := withValues s (d k)
  have extend (k : Nat) (i : Fin 6) (hi : i.val = k) : t (k+1) = withValues (t k) [(name i, .int w64 (results i))] := by
    have bound : k < (List.finRange 6).length := by simp [← hi, i.isLt]
    have atK : (List.finRange 6)[k] = i := by apply Fin.ext; simp [← hi]
    simp only [t, d, List.take_succ_eq_append_getElem bound, atK, List.map_append, List.map_cons, List.map_nil, withValues_append]
  have notWritten {k : Nat} (key : String) (h : ∀ j, name j ≠ key) : (t k).values[key]? = s.values[key]? := by
    apply withValues_keeps
    intro item mem
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp mem
    exact h j
  have orig {k : Nat} (ref : Ref) (word : UInt64) (rd : st.integer w64 ref = .ok word)
      (h : ref ∈ [c.count, c.zero, c.eight, c.nine, c.three, VeIR.intRef "%op", widthRef,
        VeIR.intRef "%data", VeIR.intRef "%accum"]) : (t k).integer w64 ref = .ok word := by
    have safe : ∀ i, n i ≠ ref.name := fun i => freshName i ref h
    have kept := (notWritten (k:=k) ref.name (fun j => safe ⟨j.val+2, by omega⟩)).trans
      (by rw [sameValues, frame₂ _ ⟨safe 0, safe 1⟩])
    unfold VeIRCore.State.integer VeIRCore.State.lookup at rd ⊢
    rwa [kept]
  have last (i : Fin 6) : (t (i.val+1)).integer w64 (VeIR.intRef (name i)) = .ok (results i) := by
    rw [extend i.val i rfl]
    exact integer_insert (t i.val) w64 (VeIR.intRef (name i)) _ rfl
  have stable (j : Nat) (i fresh : Fin 6) (point : fresh.val = j) (ne : fresh ≠ i) :
      (t (j+1)).integer w64 (VeIR.intRef (name i)) = (t j).integer w64 (VeIR.intRef (name i)) := by
    rw [extend j fresh point]
    refine integer_insert_other (t j) _ _ _ _ (fun h => ne (Fin.ext ?_))
    have same := congrArg Fin.val (distinct h)
    change fresh.val + 2 = i.val + 2 at same
    omega
  have h₀ : execInstruction (t 0) c.body[3]! = .ok (t 1) := by
    rw [extend 0 0 rfl]
    change execInstruction s (.bind (n 2) (.load .i64 (VeIR.ptrRef s!"%slot{VeIR.invocationSlot}"))) = _
    rw [execInstruction, veir_runtime_read_slot fixed₃ _ invRoom _ invocation]
    rfl
  have h₁ : execInstruction (t 1) c.body[4]! = .ok (t 2) := by
    rw [extend 1 1 rfl]
    exact execBinAt .shl (last 0) (orig _ _ nine (by simp)) (preamble_shift _ _ (by decide))
  have h₂ : execInstruction (t 2) c.body[5]! = .ok (t 3) := by
    rw [extend 2 2 rfl]
    exact execBinAt .shl (orig _ _ opRead (by simp)) (orig _ _ eight (by simp)) (preamble_shift _ _ (by decide))
  have h₃ : execInstruction (t 3) c.body[6]! = .ok (t 4) := by
    rw [extend 3 3 rfl]
    exact execBinAt .or (last 2) (orig _ _ widthRead (by simp)) rfl
  have h₄ : execInstruction (t 4) c.body[7]! = .ok (t 5) := by
    rw [extend 4 4 rfl]
    have hi := (stable 3 1 3 rfl (by decide)).trans ((stable 2 1 2 rfl (by decide)).trans (last 1))
    exact execBinAt .or hi (last 3) rfl
  have product : evalBin .mul w64 tr.size.toUInt64 3 = .ok (3*tr.size).toUInt64 := by
    simp [evalBin, BinOp.isShift, show w64.bits = 64 by rfl, runtime_mask64, UInt64.mul_comm]
  have h₅ : execInstruction (t 5) c.body[8]! = .ok (t 6) := by
    rw [extend 5 5 rfl]
    exact execBinAt .mul (orig _ _ count (by simp)) (orig _ _ three (by simp)) product
  have instAt (i : Nat) (h : i < c.body.size) : block.body[i]? = some c.body[i]! := by
    rw [code i h, Array.getElem?_eq_getElem h, getElem!_pos c.body i h]
  have keptPtr (key : String) (known : RuntimePointerName key) : (t 6).values[key]? = st.values[key]? := by
    rw [notWritten key (fun j => pointers key known ⟨j.val+2, by omega⟩), sameValues]
    exact ptrs₂ key known
  have keepPayload : (t 6).integer w64 (VeIR.intRef (n 1)) = .ok val := by
    have gone : ∀ j, name j ≠ n 1 := by
      intro j eq
      have same := congrArg Fin.val (distinct eq)
      change j.val + 2 = 1 at same
      omega
    unfold VeIRCore.State.integer VeIRCore.State.lookup at selected ⊢
    rw [show (VeIR.intRef (n 1)).name = n 1 by rfl, notWritten (k:=6) (n 1) gone, sameValues]
    exact selected
  refine ⟨t 6, .next (step_instruction (instAt 0 (by change 0 < 9; decide)) first)
    (.next (step_instruction (instAt 1 (by change 1 < 9; decide)) select)
    (.next (step_instruction (instAt 2 (by change 2 < 9; decide)) store)
    (.next (step_instruction (instAt 3 (by change 3 < 9; decide)) h₀)
    (.next (step_instruction (instAt 4 (by change 4 < 9; decide)) h₁)
    (.next (step_instruction (instAt 5 (by change 5 < 9; decide)) h₂)
    (.next (step_instruction (instAt 6 (by change 6 < 9; decide)) h₃)
    (.next (step_instruction (instAt 7 (by change 7 < 9; decide)) h₄)
    (.next (step_instruction (instAt 8 (by change 8 < 9; decide)) h₅) (.refl _))))))))), keepPayload,
    (stable 5 4 5 rfl (by decide)).trans (last 4), last 5, trace_step_fixed fixed₃ fixed keptPtr (fun _ _ => rfl) fixed₃.trace, ?_, cells, ?_⟩
  · have sameCells (b : Buffer) (i : Nat) : backingCell s₂ b i = backingCell st b i := rfl
    refine ⟨trace.1, ?_, ?_⟩
    · change backingCell s .arena VeIR.traceCountSlot = _
      rw [cells, sameCells]; simpa only [true_and, show VeIR.traceCountSlot ≠ VeIR.memoryResultSlot by decide, ite_false] using trace.2.1
    · intro k h
      change backingCell s .trace (3*k) = _ ∧ backingCell s .trace (3*k+1) = _ ∧ backingCell s .trace (3*k+2) = _
      simpa only [cells, sameCells, show Buffer.trace ≠ .arena by decide, false_and, ite_false] using trace.2.2 k h
  · intro key safe
    exact (notWritten key (fun j => safe ⟨j.val+2, by omega⟩)).trans
      (by rw [sameValues]; exact frame₂ key ⟨safe 0, safe 1⟩)

/-- The event check and the two instruction sequences within `writeTrace`. -/
structure RuntimeEventCode (setup : VeIR.Output) (capacity : Nat) (blocks : Blocks)
    (write trap dispatch : VeIRCore.Block) where
  countName : String
  testName : String
  limit : Ref
  preamble : TracePreambleCode
  suffix : TraceSuffixCode write 9
  code : ∀ j < preamble.body.size, write.body[j]? = preamble.body[j]?
  distinct : Function.Injective preamble.names
  guardCount : preamble.count = VeIR.intRef countName
  guardCapacity : EntryConstant setup limit w64 capacity.toUInt64
  guardFresh : countName ≠ limit.name
  countFresh : testName ≠ countName
  guardAt : blocks["writeTrace"]? = some write
  guardArgs : write.args = []
  trapAt : blocks["trap"]? = some trap
  trapArgs : trap.args = []
  dispatchAt : blocks["dispatch"]? = some dispatch
  dispatchArgs : dispatch.args = []
  zero : EntryConstant setup preamble.zero w64 0
  eight : EntryConstant setup preamble.eight w64 8
  nine : EntryConstant setup preamble.nine w64 9
  three : EntryConstant setup preamble.three w64 3
  one : EntryConstant setup suffix.one w64 1
  two : EntryConstant setup suffix.two w64 2
  count : suffix.count = preamble.count
  base : suffix.base = VeIR.intRef (preamble.names 7)
  header : suffix.header = VeIR.intRef (preamble.names 6)
  address : suffix.address = addrRef
  payload : suffix.payload = VeIR.intRef (preamble.names 1)
  prefixFresh : ∀ j ref, ref ∈ [preamble.count, preamble.zero, preamble.eight, preamble.nine, preamble.three,
    VeIR.intRef "%op", widthRef, VeIR.intRef "%data", VeIR.intRef "%accum", addrRef, suffix.one, suffix.two] →
      preamble.names j ≠ ref.name
  suffixFresh : ∀ ref ∈ [suffix.count, suffix.base, suffix.header, suffix.address, suffix.payload, suffix.one, suffix.two],
    ref.name ∉ suffix.writes
  guardPointers : ∀ name, RuntimePointerName name → name ≠ testName ∧ name ≠ countName
  prefixPointers : ∀ name, RuntimePointerName name → ∀ j, preamble.names j ≠ name
  suffixPointers : ∀ name, RuntimePointerName name → name ∉ suffix.writes
  guardInputs : ∀ ref ∈ [addrRef, widthRef, VeIR.intRef "%op", VeIR.intRef "%data", VeIR.intRef "%accum"],
    ref.name ≠ testName ∧ ref.name ≠ countName
  constantFrame : ∀ n w v, Instruction.bind n (.const w v) ∈ setup.constantDecls.toList →
    (n ≠ testName ∧ n ≠ countName) ∧ (∀ j, preamble.names j ≠ n) ∧ n ∉ suffix.writes

def RuntimeEventCode.event {setup : VeIR.Output} {capacity : Nat} {blocks : Blocks}
    {write trap dispatch : VeIRCore.Block} (c : RuntimeEventCode setup capacity blocks write trap dispatch) : VeIRCore.Block :=
  ⟨"event", [], #[.bind c.countName (.load .i64 (VeIR.ptrRef s!"%slot{VeIR.traceCountSlot}")),
      .bind c.testName (.icmp .ult w64 (VeIR.intRef c.countName) c.limit)],
    .condBr (VeIR.intRef c.testName w1) ⟨"writeTrace", []⟩ ⟨"trap", []⟩⟩

set_option maxHeartbeats 1400000 in
/-- Run the capacity check and, when it succeeds, append the exact event
    and set the result slot before entering the continuation tree. -/
theorem veir_event_steps {blocks : Blocks} {arity : Nat} {setup : VeIR.Output} {layout : MemoryLayout}
    {slots firstLocalSlot capacity : Nat} {write trap dispatch : VeIRCore.Block}
    (c : RuntimeEventCode setup capacity blocks write trap dispatch)
    (st : VeIRCore.State) (mem : Memory) (tr : Array RuntimeEvent) (op : MemOp)
    (addr data accum inv : UInt64) (width : Nat)
    (live : ConstantsLive setup st) (fixed : RuntimeFixed setup layout slots firstLocalSlot capacity st)
    (recorded : TraceMatches capacity tr st) (agrees : MemoryMatches layout mem st)
    (room : VeIR.memoryResultSlot < slots) (capBound : capacity * 3 < 2^63)
    (invAt : backingCell st .arena VeIR.invocationSlot = some inv)
    (address : st.integer w64 addrRef = .ok addr) (span : st.integer w64 widthRef = .ok width.toUInt64)
    (opAt : st.integer w64 (VeIR.intRef "%op") = .ok op.code)
    (dataAt : st.integer w64 (VeIR.intRef "%data") = .ok data)
    (accumAt : st.integer w64 (VeIR.intRef "%accum") = .ok accum) :
    let ev : RuntimeEvent := ⟨inv, op, addr, width, if op == .store then data else accum⟩
    ∃ fuel next, Steps blocks arity ⟨c.event, 0, st⟩ fuel
        ⟨if tr.size < capacity then dispatch else trap, 0, next⟩ ∧
      ConstantsLive setup next ∧ RuntimeFixed setup layout slots firstLocalSlot capacity next ∧
      MemoryMatches layout mem next ∧
      (tr.size < capacity → TraceMatches capacity (tr.push ev) next ∧
        backingCell next .arena VeIR.memoryResultSlot = some ev.value) ∧
      (∀ i, i ≠ VeIR.traceCountSlot → i ≠ VeIR.memoryResultSlot →
        backingCell next .arena i = backingCell st .arena i) ∧
      (∀ i, backingCell next .localInit i = backingCell st .localInit i) ∧
      ∀ name, (name ≠ c.testName ∧ name ≠ c.countName) → (∀ j, c.preamble.names j ≠ name) →
        name ∉ c.suffix.writes → next.values[name]? = st.values[name]? := by
  dsimp only
  have traceRoom : VeIR.traceCountSlot < slots := by
    have h : VeIR.traceCountSlot < VeIR.memoryResultSlot := by decide
    omega
  have invRoom : VeIR.invocationSlot < slots := by
    have h : VeIR.invocationSlot < VeIR.memoryResultSlot := by decide
    omega
  let Preserve := fun (next : VeIRCore.State) => ∀ name, name ≠ c.testName → name ≠ c.countName →
    next.values[name]? = st.values[name]?
  have guardFixed (next : VeIRCore.State) (heap : next.memory = st.memory) (keeps : Preserve next) :=
    runtime_fixed_values fixed (t := next) (fun n h => keeps n (c.guardPointers n h).1 (c.guardPointers n h).2) heap
  have guardLive (next : VeIRCore.State) (keeps : Preserve next) : ConstantsLive setup next := by
    intro n w v known
    have safe := (c.constantFrame n w v known).1
    simpa only [VeIRCore.State.integer, VeIRCore.State.lookup, VeIR.intRef, keeps n safe.1 safe.2] using live n w v known
  by_cases full : tr.size < capacity
  · let count := VeIR.intRef c.countName
    let loaded := writeInt st c.countName w64 tr.size.toUInt64
    have load : execInstruction st (.bind c.countName (.load .i64 (VeIR.ptrRef s!"%slot{VeIR.traceCountSlot}"))) = .ok loaded := by
      rw [execInstruction, veir_runtime_read_slot fixed _ traceRoom _ recorded.2.1]
      rfl
    have countRead : loaded.integer w64 count = .ok tr.size.toUInt64 := integer_insert st w64 count _ rfl
    have capRead : loaded.integer w64 c.limit = .ok capacity.toUInt64 :=
      (integer_insert_other st _ _ _ _ c.guardFresh).trans (c.guardCapacity.read live)
    have compare : tr.size.toUInt64 < capacity.toUInt64 := by
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', UInt64.toNat_ofNat']
      rw [Nat.mod_eq_of_lt, Nat.mod_eq_of_lt] <;> omega
    let mid := writeInt loaded c.testName w1 (truth (tr.size.toUInt64 < capacity.toUInt64))
    have entered : Steps blocks arity ⟨c.event, 0, st⟩ 3 ⟨write, 0, mid⟩ :=
      .next (step_instruction rfl load) (veir_runtime_ult_steps blocks arity c.event write loaded
        1 count c.limit _ _ c.testName _ _ countRead capRead rfl rfl rfl (by simpa only [compare, ite_true] using c.guardAt) c.guardArgs)
    have keeps : Preserve mid := fun n ht hc => by
      simp [mid, loaded, Std.HashMap.getElem?_insert, Ne.symm ht, Ne.symm hc]
    have oldAt {ref : Ref} {word : UInt64} (safe : ref.name ≠ c.testName ∧ ref.name ≠ c.countName)
        (h : st.integer w64 ref = .ok word) : mid.integer w64 ref = .ok word := by
      simpa only [VeIRCore.State.integer, VeIRCore.State.lookup, keeps _ safe.1 safe.2] using h
    have counted : mid.integer w64 c.preamble.count = .ok tr.size.toUInt64 := by
      rw [c.guardCount]
      exact (integer_insert_other loaded _ _ _ count c.countFresh).trans countRead
    have midLive := guardLive mid keeps
    have midFixed := guardFixed mid rfl keeps
    let ev : RuntimeEvent := ⟨inv, op, addr, width, if op == .store then data else accum⟩
    obtain ⟨prep, preSteps, payload, header, base, prepFixed, prepTrace, preCells, preFrame⟩ :=
      veir_trace_preamble_steps blocks arity write c.preamble setup layout slots firstLocalSlot capacity mid tr op
        addr data accum inv width c.code midFixed room invRoom invAt recorded c.distinct
        (fun j ref h => c.prefixFresh j ref (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; rcases h with h | h | h | h | h | h | h | h | h <;> simp [h]))
        c.prefixPointers (c.zero.read midLive) (c.eight.read midLive) (c.nine.read midLive) (c.three.read midLive)
        counted (oldAt (c.guardInputs _ (by simp)) opAt) (oldAt (c.guardInputs _ (by simp)) span)
        (oldAt (c.guardInputs _ (by simp)) dataAt) (oldAt (c.guardInputs _ (by simp)) accumAt)
    have prepLive : ConstantsLive setup prep := by
      intro n w v known
      simpa only [VeIRCore.State.integer, VeIRCore.State.lookup, VeIR.intRef,
        preFrame n (c.constantFrame n w v known).2.1] using midLive n w v known
    have prepRead (ref : Ref) (x : UInt64) (unchanged : ∀ j, c.preamble.names j ≠ ref.name)
        (atRef : mid.integer w64 ref = .ok x) : prep.integer w64 ref = .ok x := by
      simpa only [VeIRCore.State.integer, VeIRCore.State.lookup, preFrame _ unchanged] using atRef
    obtain ⟨next, writeSteps, nextFixed, nextTrace, writeCells, writeFrame⟩ := veir_trace_suffix_steps
      blocks arity write 9 setup layout slots firstLocalSlot capacity prep dispatch tr ev c.suffix prepFixed prepTrace
      full capBound traceRoom
      (c.count ▸ prepRead _ _ (fun j => c.prefixFresh j _ (by simp)) counted)
      (c.base.symm ▸ base) (c.header.symm ▸ header)
      (c.address.symm ▸ prepRead _ _ (fun j => c.prefixFresh j _ (by simp)) (oldAt (c.guardInputs _ (by simp)) address))
      (c.payload.symm ▸ payload) (c.one.read prepLive) (c.two.read prepLive) c.suffixFresh c.suffixPointers
      c.dispatchAt c.dispatchArgs
    have saved (b : Buffer) (i : Nat) (noTrace : b ≠ .trace) (noCount : b ≠ .arena ∨ i ≠ VeIR.traceCountSlot) :
        backingCell next b i = if b = .arena ∧ i = VeIR.memoryResultSlot then some ev.value else backingCell st b i :=
      (writeCells b i noTrace noCount).trans (preCells b i)
    refine ⟨23, next, ?_, ?_, nextFixed, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [full, ite_true] using entered.trans (preSteps.trans writeSteps)
    · intro n w v known
      simpa only [VeIRCore.State.integer, VeIRCore.State.lookup, VeIR.intRef,
        writeFrame n (c.constantFrame n w v known).2.2] using prepLive n w v known
    · intro i r found off bound
      simp only [saved .byteInit _ (by decide) (Or.inl (by decide)), saved (.region i) _ (by simp) (Or.inl (by simp)),
        show Buffer.byteInit ≠ .arena by decide, show Buffer.region i ≠ .arena by simp, false_and, ite_false]
      exact agrees i r found off bound
    · intro _
      exact ⟨nextTrace, by simp [saved .arena VeIR.memoryResultSlot (by decide) (Or.inr (by decide)), ev]⟩
    · intro i noCount noResult
      simp [saved .arena i (by decide) (Or.inr noCount), noResult]
    · intro i
      simp [saved .localInit i (by decide) (Or.inl (by decide))]
    · intro name guard prefixSafe suffixSafe
      exact (writeFrame name suffixSafe).trans ((preFrame name prefixSafe).trans (keeps name guard.1 guard.2))
  · obtain ⟨next, ran, heap, frame⟩ := veir_event_overflow_steps blocks arity trap setup layout slots firstLocalSlot
      capacity st c.countName c.testName c.limit fixed traceRoom tr recorded (by omega) (c.guardCapacity.read live)
      c.guardFresh c.trapAt c.trapArgs
    refine ⟨3, next, ?_, guardLive next frame, guardFixed next heap frame, ?_, fun h => (full h).elim,
      fun _ _ _ => by simp only [backingCell, heap], fun _ => by simp only [backingCell, heap], ?_⟩
    · simpa only [full, ite_false, RuntimeEventCode.event] using ran
    · intro i r found off bound
      simpa only [backingCell, heap] using agrees i r found off bound
    · exact fun name guard _ _ => frame name guard.1 guard.2

end Silmaril.Proofs.Machine.BNIL.VeIRSound
