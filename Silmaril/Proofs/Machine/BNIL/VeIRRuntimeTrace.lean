module

public import Silmaril.Proofs.Machine.BNIL.VeIRRuntimeLoop
import all Silmaril.Proofs.Machine.BNIL.VeIRRuntimeBase
import all Silmaril.Proofs.Machine.BNIL.VeIRRuntimeRegions

@[expose] public section

namespace Silmaril.Proofs.Machine.BNIL.VeIRSound

open Silmaril.Machine.BNIL VeIRCore

local instance : LawfulBEq Buffer where
  eq_of_beq := by intro a b h; cases a <;> cases b <;> simp_all [BEq.beq, instBEqBuffer.beq]
  rfl := by intro a; cases a <;> simp [BEq.beq, instBEqBuffer.beq]

/-- Execute the dynamic trace GEP and the store for one field of the
    emitted trace record. The entire heap except that cell is framed. -/
theorem veir_trace_field_steps (blocks : Blocks) (arity : Nat) (block : VeIRCore.Block) (pc : Nat)
    (st : VeIRCore.State) (index value : Ref) (ptrName : String) (alloc : Allocation)
    (count capacity field : Nat) (word : UInt64)
    (room : count < capacity) (fieldBound : field < 3) (limit : capacity * 3 < 2^63)
    (tracePtr : st.values["%trace"]? = some (.ptr ⟨.trace, 0⟩))
    (traceAt : st.memory[Buffer.trace]? = some alloc) (kind : alloc.elem = .i64)
    (size : alloc.size = max 1 (capacity * 3))
    (indexRead : st.integer w64 index = .ok (3 * count + field).toUInt64)
    (valueRead : st.integer w64 value = .ok word) (fresh : ptrName ≠ value.name)
    (gep : block.body[pc]? = some (.bind ptrName (.gepDyn .i64 (VeIR.ptrRef "%trace") index)))
    (store : block.body[pc+1]? = some (.store .i64 value (VeIR.ptrRef ptrName))) :
    ∃ next, Steps blocks arity ⟨block, pc, st⟩ 2 ⟨block, pc+2, next⟩ ∧
      next.memory[Buffer.trace]? = some {alloc with cells := alloc.cells.insert (3 * count + field) word} ∧
      (∀ (b : Buffer), b ≠ .trace → next.memory[b]? = st.memory[b]?) ∧
      (∀ (b : Buffer) i, backingCell next b i =
        if b = .trace ∧ i = 3 * count + field then some word else backingCell st b i) ∧
      ∀ name, ptrName ≠ name → next.values[name]? = st.values[name]? := by
  let slot := 3 * count + field
  have inRange : slot < capacity * 3 := by
    have h := veir_trace_index_bound count capacity field room fieldBound
    omega
  have fits : slot.toUInt64.toNat = slot := veir_toNat_of_lt (by omega)
  let p : Pointer := ⟨.trace, (slot : Int)⟩
  let mid := writePtr st ptrName p
  have base := runtime_pointer st "%trace" ⟨.trace, 0⟩ tracePtr
  have gepEval := veir_gep_backingCell st .i64 (VeIR.ptrRef "%trace") index .trace 0 slot.toUInt64 alloc
    base indexRead (by rw [fits]; omega) traceAt kind
  have computed : execInstruction st (.bind ptrName (.gepDyn .i64 (VeIR.ptrRef "%trace") index)) = .ok mid := by
    rw [execInstruction, gepEval, fits, Nat.zero_add]
    rfl
  have reads : mid.integer w64 value = .ok word := (integer_insert_other st _ _ _ _ fresh).trans valueRead
  have ptr : mid.pointer (VeIR.ptrRef ptrName) = .ok p := runtime_pointer mid ptrName p (by simp [mid])
  have inside : slot < alloc.size := by rw [size]; exact Nat.lt_of_lt_of_le inRange (Nat.le_max_right _ _)
  let next : VeIRCore.State := {mid with memory := mid.memory.insert .trace {alloc with cells := alloc.cells.insert slot word}}
  have stored : execInstruction mid (.store .i64 value (VeIR.ptrRef ptrName)) = .ok next := by
    have readable : mid.integer Element.i64.width value = .ok word := reads
    have checked : checkedAccess mid p .i64 = .ok alloc := by
      simp [p, checkedAccess, allocation, mid, traceAt, kind, inside, bind, Except.bind, pure, Except.pure]
    simp only [execInstruction, readable, ptr, checked, bind, Except.bind, pure, Except.pure]
    rfl
  obtain ⟨other, wrote, _, cells⟩ :=
    veir_store_backingCell mid (VeIR.ptrRef ptrName) value .i64 .trace slot alloc word reads ptr traceAt kind inside
  rw [stored] at wrote
  cases Except.ok.inj wrote
  refine ⟨next, .next (step_instruction gep computed) (.next (step_instruction store stored) (.refl _)),
    by simp [next, slot], ?_, cells, ?_⟩
  · intro b h
    simp [next, mid, Std.HashMap.getElem?_insert, Ne.symm h]
  · intro name h
    simp [next, mid, Std.HashMap.getElem?_insert, h]

/-- Finish the successful `writeTrace` suffix by adding one to the saved
    count, storing it to the arena, and entering the dispatcher. -/
theorem veir_trace_count_dispatch_steps (blocks : Blocks) (arity : Nat) (block : VeIRCore.Block) (pc : Nat)
    (setup : VeIR.Output) (layout : MemoryLayout) (slots firstLocalSlot capacity : Nat)
    (st : VeIRCore.State) (dest : VeIRCore.Block) (count one : Ref) (nextName : String) (countValue : Nat)
    (fixed : RuntimeFixed setup layout slots firstLocalSlot capacity st) (slotBound : VeIR.traceCountSlot < slots)
    (countRead : st.integer w64 count = .ok countValue.toUInt64) (oneRead : st.integer w64 one = .ok 1)
    (add : block.body[pc]? = some (.bind nextName (.binop .add w64 count one)))
    (write : block.body[pc+1]? = some (.store .i64 (VeIR.intRef nextName) (VeIR.ptrRef s!"%slot{VeIR.traceCountSlot}")))
    (ended : block.body[pc+2]? = none) (term : block.term = .br ⟨"dispatch", []⟩)
    (found : blocks["dispatch"]? = some dest) (args : dest.args = [])
    (nameSafe : ∀ name ptr, st.values[name]? = some (.ptr ptr) → nextName ≠ name) :
    ∃ next, Steps blocks arity ⟨block, pc, st⟩ 3 ⟨dest, 0, next⟩ ∧
      RuntimeFixed setup layout slots firstLocalSlot capacity next ∧
      (∀ b i, backingCell next b i =
        if b = .arena ∧ i = VeIR.traceCountSlot then some (countValue+1).toUInt64 else backingCell st b i) ∧
      ∀ name, nextName ≠ name → next.values[name]? = st.values[name]? := by
  let word := (countValue+1).toUInt64
  let mid := writeInt st nextName w64 word
  have stepAdd : execInstruction st (.bind nextName (.binop .add w64 count one)) = .ok mid := by
    simp [execInstruction, evalOp, countRead, oneRead, evalBin, BinOp.isShift, show w64.bits = 64 by rfl,
      runtime_mask64, bind, Except.bind, pure, Except.pure, mid, word]
  have safe (name : String) (ptr : Pointer) (h : st.values[name]? = some (.ptr ptr)) : mid.values[name]? = some (.ptr ptr) := by
    simpa [mid, Std.HashMap.getElem?_insert, nameSafe name ptr h] using h
  have midFixed : RuntimeFixed setup layout slots firstLocalSlot capacity mid := by
    refine ⟨safe _ _ fixed.arenaPtr, ?_, safe _ _ fixed.localInitPtr, fixed.localInit, ?_,
      safe _ _ fixed.tracePtr, fixed.trace, safe _ _ fixed.byteInitPtr, fixed.byteInit, ?_⟩
    · obtain ⟨a, h, elem, size, indexed⟩ := fixed.arena
      exact ⟨a, h, elem, size, fun i hi => ⟨safe _ _ (indexed i hi).1, (indexed i hi).2⟩⟩
    · exact fun i lo hi => safe _ _ (fixed.localInitSlots i lo hi)
    · intro i r located
      obtain ⟨ptr, memory⟩ := fixed.regions i r located
      exact ⟨safe _ _ ptr, memory⟩
  have read : mid.integer w64 (VeIR.intRef nextName) = .ok word := integer_insert st w64 (VeIR.intRef nextName) _ rfl
  obtain ⟨next, stored, values, invariant, cell⟩ :=
    veir_runtime_write_slot midFixed VeIR.traceCountSlot slotBound (VeIR.intRef nextName) word read
  have ran : Steps blocks arity ⟨block, pc, st⟩ 3 ⟨dest, 0, next⟩ :=
    .next (step_instruction add stepAdd) (.next (step_instruction write stored)
      (.next (step_empty_branch ended term found args) (.refl _)))
  refine ⟨next, ran, invariant, cell, ?_⟩
  intro name h
  simp [values, mid, Std.HashMap.getElem?_insert, h]

private theorem trace_step_fixed {setup : VeIR.Output} {layout : MemoryLayout} {slots firstLocalSlot capacity : Nat}
    {initial st next : VeIRCore.State} (fixed : RuntimeFixed setup layout slots firstLocalSlot capacity st)
    (original : RuntimeFixed setup layout slots firstLocalSlot capacity initial)
    (ptrs : ∀ (name : String) (p : Pointer), initial.values[name]? = some (.ptr p) → next.values[name]? = some (.ptr p))
    (heap : ∀ (b : Buffer), b ≠ .trace → next.memory[b]? = st.memory[b]?)
    (trace : ∃ a : Allocation, next.memory[Buffer.trace]? = some a ∧ a.elem = .i64 ∧
      a.size = max 1 (capacity * 3) ∧ ∀ i < capacity * 3, (a.cells[i]?).isSome = true) :
    RuntimeFixed setup layout slots firstLocalSlot capacity next := by
  refine ⟨ptrs _ _ original.arenaPtr, ?_, ptrs _ _ original.localInitPtr, ?_,
    (fun i lo hi => ptrs _ _ (original.localInitSlots i lo hi)), ptrs _ _ original.tracePtr,
    trace, ptrs _ _ original.byteInitPtr, ?_, ?_⟩
  · rw [heap .arena (by decide)]
    obtain ⟨a, h, elem, size, indexed⟩ := fixed.arena
    obtain ⟨_, _, _, _, before⟩ := original.arena
    exact ⟨a, h, elem, size, fun i hi => ⟨ptrs _ _ (before i hi).1, (indexed i hi).2⟩⟩
  · rw [heap .localInit (by decide)]; exact fixed.localInit
  · rw [heap .byteInit (by decide)]; exact fixed.byteInit
  · intro i r h
    rw [heap (.region i) (by simp)]
    exact ⟨ptrs _ _ (original.regions i r h).1, (fixed.regions i r h).2⟩

/-- Emit the successful trace suffix starting at its computed base index.
    Field zero uses the base. Fields one and two each add their hoisted
    offset before the dynamic GEP and store. The predicate describes just
    the instruction sequence, including the final count update and edge. -/
structure TraceSuffixCode (block : VeIRCore.Block) (pc : Nat) where
  count : Ref
  base : Ref
  header : Ref
  address : Ref
  payload : Ref
  one : Ref
  two : Ref
  ptr0 : String
  ptr1 : String
  ptr2 : String
  index1 : String
  index2 : String
  nextCount : String
  gep0 : block.body[pc]? = some (.bind ptr0 (.gepDyn .i64 (VeIR.ptrRef "%trace") base))
  store0 : block.body[pc+1]? = some (.store .i64 header (VeIR.ptrRef ptr0))
  add1 : block.body[pc+2]? = some (.bind index1 (.binop .add w64 base one))
  gep1 : block.body[pc+3]? = some (.bind ptr1 (.gepDyn .i64 (VeIR.ptrRef "%trace") (VeIR.intRef index1)))
  store1 : block.body[pc+4]? = some (.store .i64 address (VeIR.ptrRef ptr1))
  add2 : block.body[pc+5]? = some (.bind index2 (.binop .add w64 base two))
  gep2 : block.body[pc+6]? = some (.bind ptr2 (.gepDyn .i64 (VeIR.ptrRef "%trace") (VeIR.intRef index2)))
  store2 : block.body[pc+7]? = some (.store .i64 payload (VeIR.ptrRef ptr2))
  increment : block.body[pc+8]? = some (.bind nextCount (.binop .add w64 count one))
  save : block.body[pc+9]? = some (.store .i64 (VeIR.intRef nextCount) (VeIR.ptrRef s!"%slot{VeIR.traceCountSlot}"))
  ended : block.body[pc+10]? = none
  term : block.term = .br ⟨"dispatch", []⟩

def TraceSuffixCode.writes {block : VeIRCore.Block} {pc : Nat} (c : TraceSuffixCode block pc) : List String :=
  [c.ptr0, c.index1, c.ptr1, c.index2, c.ptr2, c.nextCount]

set_option maxHeartbeats 1000000 in
/-- Execute one complete trace-record write and enter dispatch. The three
    stored fields and the count word extend `TraceMatches` by one event.
    Other arena words and all other allocations are unaffected. -/
theorem veir_trace_suffix_steps (blocks : Blocks) (arity : Nat) (block : VeIRCore.Block) (pc : Nat)
    (setup : VeIR.Output) (layout : MemoryLayout) (slots firstLocalSlot capacity : Nat)
    (st : VeIRCore.State) (dest : VeIRCore.Block) (tr : Array RuntimeEvent) (ev : RuntimeEvent)
    (code : TraceSuffixCode block pc) (fixed : RuntimeFixed setup layout slots firstLocalSlot capacity st)
    (trace : TraceMatches capacity tr st) (room : tr.size < capacity) (limit : capacity * 3 < 2^63)
    (slotBound : VeIR.traceCountSlot < slots)
    (count : st.integer w64 code.count = .ok tr.size.toUInt64)
    (base : st.integer w64 code.base = .ok (3 * tr.size).toUInt64)
    (header : st.integer w64 code.header = .ok ev.header)
    (address : st.integer w64 code.address = .ok ev.address)
    (payload : st.integer w64 code.payload = .ok ev.value)
    (one : st.integer w64 code.one = .ok 1) (two : st.integer w64 code.two = .ok 2)
    (keep : ∀ ref ∈ [code.count, code.base, code.header, code.address, code.payload, code.one, code.two],
      ref.name ∉ code.writes)
    (ptrSafe : ∀ name p, st.values[name]? = some (.ptr p) → name ∉ code.writes)
    (countDistinct : ∀ name ∈ [code.ptr0, code.index1, code.ptr1, code.index2, code.ptr2], code.nextCount ≠ name)
    (found : blocks["dispatch"]? = some dest) (args : dest.args = []) :
    ∃ next, Steps blocks arity ⟨block, pc, st⟩ 11 ⟨dest, 0, next⟩ ∧
      RuntimeFixed setup layout slots firstLocalSlot capacity next ∧ TraceMatches capacity (tr.push ev) next ∧
      (∀ (b : Buffer) i, b ≠ .trace → b ≠ .arena ∨ i ≠ VeIR.traceCountSlot → backingCell next b i = backingCell st b i) ∧
      ∀ name, name ∉ code.writes → next.values[name]? = st.values[name]? := by
  let n := tr.size
  let Preserve := fun s : VeIRCore.State => ∀ name, name ∉ code.writes → s.values[name]? = st.values[name]?
  have fresh (key name : String) (h : key ∈ code.writes) (safe : name ∉ code.writes) : key ≠ name :=
    fun eq => safe (eq ▸ h)
  have read {s : VeIRCore.State} (preserved : Preserve s) (ref : Ref) (w : UInt64)
      (member : ref ∈ [code.count, code.base, code.header, code.address, code.payload, code.one, code.two])
      (v : st.integer w64 ref = .ok w) : s.integer w64 ref = .ok w := by
    simpa only [VeIRCore.State.integer, VeIRCore.State.lookup, preserved _ (keep _ member)] using v
  have put (i pos : Nat) (s : VeIRCore.State) (ref idx : Ref) (key : String) (v : UInt64)
      (hasRoom : i < 3) (ident : key ∈ code.writes) (safe : key ≠ ref.name)
      (hf : RuntimeFixed setup layout slots firstLocalSlot capacity s) (preserved : Preserve s)
      (amount : s.integer w64 idx = .ok (3*n+i).toUInt64) (value : s.integer w64 ref = .ok v)
      (gep : block.body[pos]? = some (.bind key (.gepDyn .i64 (VeIR.ptrRef "%trace") idx)))
      (store : block.body[pos+1]? = some (.store .i64 ref (VeIR.ptrRef key))) :
      ∃ t, Steps blocks arity ⟨block, pos, s⟩ 2 ⟨block, pos+2, t⟩ ∧
        RuntimeFixed setup layout slots firstLocalSlot capacity t ∧ Preserve t ∧
        (∀ name, key ≠ name → t.values[name]? = s.values[name]?) ∧
        ∀ (b : Buffer) j, backingCell t b j = if b = .trace ∧ j = 3*n+i then some v else backingCell s b j := by
    obtain ⟨a, atTrace, kind, len, cells⟩ := hf.trace
    obtain ⟨t, ran, traceAt, heap, frame, names⟩ := veir_trace_field_steps blocks arity block pos s idx ref key a n capacity i v
      room hasRoom limit hf.tracePtr atTrace kind len amount value safe gep store
    have ptrs (name : String) (p : Pointer) (atPtr : st.values[name]? = some (.ptr p)) :
        t.values[name]? = some (.ptr p) := by
      have safe := ptrSafe name p atPtr
      exact (names name (fresh key name ident safe)).trans ((preserved name safe).trans atPtr)
    refine ⟨t, ran, trace_step_fixed hf fixed ptrs heap ⟨_, traceAt, kind, len, ?_⟩,
      fun name h => (names name (fresh key name ident h)).trans (preserved name h), names, frame⟩
    · intro k hk
      by_cases eq : 3*n+i = k <;> simp [Std.HashMap.getElem?_insert, eq, cells k hk]
  have plus (s : VeIRCore.State) (pos field : Nat) (key : String) (offset : Ref)
      (readBase : s.integer w64 code.base = .ok (3*n).toUInt64)
      (readOffset : s.integer w64 offset = .ok field.toUInt64)
      (hf : RuntimeFixed setup layout slots firstLocalSlot capacity s) (preserved : Preserve s)
      (member : key ∈ code.writes)
      (atInstr : block.body[pos]? = some (.bind key (.binop .add w64 code.base offset))) :
      ∃ t, Steps blocks arity ⟨block, pos, s⟩ 1 ⟨block, pos+1, t⟩ ∧
        t.integer w64 (VeIR.intRef key) = .ok (3*n+field).toUInt64 ∧
        RuntimeFixed setup layout slots firstLocalSlot capacity t ∧ Preserve t ∧ t.memory = s.memory ∧
        ∀ name, key ≠ name → t.values[name]? = s.values[name]? := by
    let word := (3*n+field).toUInt64
    let t := writeInt s key w64 word
    have added : execInstruction s (.bind key (.binop .add w64 code.base offset)) = .ok t := by
      simp [execInstruction, evalOp, readBase, readOffset, evalBin, BinOp.isShift, show w64.bits = 64 by rfl,
        runtime_mask64, word, t, bind, Except.bind, pure, Except.pure]
    have names (name : String) (h : key ≠ name) : t.values[name]? = s.values[name]? := by
      simp [t, Std.HashMap.getElem?_insert, h]
    have ptrs (name : String) (p : Pointer) (ptr : st.values[name]? = some (.ptr p)) : t.values[name]? = some (.ptr p) := by
      have safe := ptrSafe name p ptr
      exact (names name (fresh key name member safe)).trans ((preserved name safe).trans ptr)
    refine ⟨t, .next (step_instruction atInstr added) (.refl _), integer_insert s w64 (VeIR.intRef key) word rfl,
      trace_step_fixed hf fixed ptrs (fun _ _ => rfl) hf.trace, ?_, rfl, names⟩
    exact fun name h => (names name (fresh key name member h)).trans (preserved name h)
  have mk (key : String) (hit : key ∈ code.writes) (ref : Ref)
      (r : ref ∈ [code.count, code.base, code.header, code.address, code.payload, code.one, code.two]) : key ≠ ref.name :=
    fresh key ref.name hit (keep ref r)
  obtain ⟨s₀, ran₀, fix₀, preserved₀, names₀, frame₀⟩ := put 0 pc st code.header code.base code.ptr0 ev.header
    (by decide) (by simp [TraceSuffixCode.writes]) (mk _ (by simp [TraceSuffixCode.writes]) _ (by simp))
    fixed (fun _ _ => rfl) (by simpa only [Nat.add_zero] using base) header code.gep0 code.store0
  obtain ⟨s₁, ran₁, idx₁, fix₁, preserved₁, mem₁, names₁⟩ := plus s₀ (pc+2) 1 code.index1 code.one
    (read preserved₀ _ _ (by simp) base) (read preserved₀ _ _ (by simp) one) fix₀ preserved₀
    (by simp [TraceSuffixCode.writes]) code.add1
  obtain ⟨s₂, ran₂, fix₂, preserved₂, names₂, frame₂⟩ := put 1 (pc+3) s₁ code.address (VeIR.intRef code.index1) code.ptr1 ev.address
    (by decide) (by simp [TraceSuffixCode.writes]) (mk _ (by simp [TraceSuffixCode.writes]) _ (by simp))
    fix₁ preserved₁ idx₁ (read preserved₁ _ _ (by simp) address) code.gep1 code.store1
  obtain ⟨s₃, ran₃, idx₂, fix₃, preserved₃, mem₃, names₃⟩ := plus s₂ (pc+5) 2 code.index2 code.two
    (read preserved₂ _ _ (by simp) base) (read preserved₂ _ _ (by simp) two) fix₂ preserved₂
    (by simp [TraceSuffixCode.writes]) code.add2
  obtain ⟨s₄, ran₄, fix₄, preserved₄, names₄, frame₄⟩ := put 2 (pc+6) s₃ code.payload (VeIR.intRef code.index2) code.ptr2 ev.value
    (by decide) (by simp [TraceSuffixCode.writes]) (mk _ (by simp [TraceSuffixCode.writes]) _ (by simp))
    fix₃ preserved₃ idx₂ (read preserved₃ _ _ (by simp) payload) code.gep2 code.store2
  have slice (name : String) (ptr : Pointer) (initial : s₄.values[name]? = some (.ptr ptr)) : code.nextCount ≠ name := by
    intro eq
    subst name
    rw [names₄ _ (countDistinct _ (by simp)).symm, names₃ _ (countDistinct _ (by simp)).symm,
      names₂ _ (countDistinct _ (by simp)).symm, names₁ _ (countDistinct _ (by simp)).symm,
      names₀ _ (countDistinct _ (by simp)).symm] at initial
    exact ptrSafe _ _ initial (by simp [TraceSuffixCode.writes])
  obtain ⟨next, finish, fixedNext, frame, values⟩ := veir_trace_count_dispatch_steps blocks arity block (pc+8)
    setup layout slots firstLocalSlot capacity s₄ dest code.count code.one code.nextCount n fix₄ slotBound
    (read preserved₄ _ _ (by simp) count) (read preserved₄ _ _ (by simp) one) code.increment code.save
    code.ended code.term found args slice
  have cells (b : Buffer) (i : Nat) : backingCell next b i =
      if b = .arena ∧ i = VeIR.traceCountSlot then some (n+1).toUInt64
      else if b = .trace ∧ i = 3*n+2 then some ev.value
      else if b = .trace ∧ i = 3*n+1 then some ev.address
      else if b = .trace ∧ i = 3*n then some ev.header else backingCell st b i := by
    have same₁ : backingCell s₁ b i = backingCell s₀ b i := by simp only [backingCell, mem₁]
    have same₃ : backingCell s₃ b i = backingCell s₂ b i := by simp only [backingCell, mem₃]
    simp only [frame, frame₄, same₃, frame₂, same₁, frame₀, Nat.add_zero]
  have ran := ran₀.trans (ran₁.trans (ran₂.trans (ran₃.trans (ran₄.trans finish))))
  refine ⟨next, ran, fixedNext, veir_trace_matches_push ev room trace ?_ ?_ ?_ ?_ ?_, ?_, ?_⟩
  · intro i h
    have h₀ : i ≠ 3*n := by omega
    have h₁ : i ≠ 3*n+1 := by omega
    have h₂ : i ≠ 3*n+2 := by omega
    simp [cells, h₀, h₁, h₂]
  · change backingCell next .arena VeIR.traceCountSlot = some (n+1).toUInt64
    simp [cells]
  · change backingCell next .trace (3*n) = some ev.header
    simp [cells]
  · change backingCell next .trace (3*n+1) = some ev.address
    simp [cells]
  · change backingCell next .trace (3*n+2) = some ev.value
    simp [cells]
  · intro b i notTrace other
    simp [cells, notTrace, show ¬(b = .arena ∧ i = VeIR.traceCountSlot) from by
      intro both; exact other.elim (fun h => h both.1) (fun h => h both.2)]
  · intro name safe
    exact (values name (fresh code.nextCount name (by simp [TraceSuffixCode.writes]) safe)).trans (preserved₄ name safe)

/-- Resume dispatch preserves the runtime invariants and every backing cell.
    In particular, this applies after `veir_trace_suffix_steps` has extended
    the trace and stored the new count. -/
theorem veir_resume_invariant_steps (blocks : Blocks) (arity : Nat) (resumes : Array String)
    (setup : VeIR.Output) (layout : MemoryLayout) (slots firstLocalSlot capacity : Nat)
    (st : VeIRCore.State) (mem : Memory) (tr : Array RuntimeEvent)
    (key : UInt64) (target : String) (dest : VeIRCore.Block)
    (limit : resumes.size < 2^64)
    (present : ∀ b ∈ (VeIR.Dispatch.build resumes 0 resumes.size).blocks "dispatch", blocks[b.label]? = some b)
    (resume : st.integer w64 (VeIR.intRef "%resume") = .ok key)
    (index : resumes[key.toNat]? = some target) (found : blocks[target]? = some dest) (args : dest.args = [])
    (live : ConstantsLive setup st) (fixed : RuntimeFixed setup layout slots firstLocalSlot capacity st)
    (agrees : MemoryMatches layout mem st) (trace : TraceMatches capacity tr st)
    (constants : ∀ name w word, Instruction.bind name (.const w word) ∈ setup.constantDecls.toList →
      DispatchPreserved (VeIR.Dispatch.build resumes 0 resumes.size) "dispatch" name)
    (pointers : ∀ name p, st.values[name]? = some (.ptr p) →
      DispatchPreserved (VeIR.Dispatch.build resumes 0 resumes.size) "dispatch" name) :
    let tree := VeIR.Dispatch.build resumes 0 resumes.size
    ∃ fuel next, Steps blocks arity ⟨tree.entryBlock "dispatch", 0, st⟩ fuel ⟨dest, 0, next⟩ ∧
      ConstantsLive setup next ∧ RuntimeFixed setup layout slots firstLocalSlot capacity next ∧
      MemoryMatches layout mem next ∧ TraceMatches capacity tr next ∧ next.memory = st.memory ∧
      ∀ name, DispatchPreserved tree "dispatch" name → next.values[name]? = st.values[name]? := by
  obtain ⟨fuel, next, ran, memory, preserved⟩ := veir_access_resume_steps blocks arity resumes st key target dest
    limit present resume index found args
  have stable (name : String) (p : Pointer) (h : st.values[name]? = some (.ptr p)) : next.values[name]? = some (.ptr p) :=
    (preserved name (pointers name p h)).trans h
  have hl : ConstantsLive setup next := by
    intro name w word decl
    simpa only [VeIRCore.State.integer, VeIRCore.State.lookup, preserved name (constants name w word decl)] using
      live name w word decl
  have hf := trace_step_fixed fixed fixed stable (fun _ _ => by rw [memory]) (by simpa only [memory] using fixed.trace)
  refine ⟨fuel, next, ran, hl, hf, ?_, ?_, memory, preserved⟩
  · intro i r h off within
    simpa only [backingCell, memory] using agrees i r h off within
  · simpa only [TraceMatches, backingCell, memory] using trace

end Silmaril.Proofs.Machine.BNIL.VeIRSound
