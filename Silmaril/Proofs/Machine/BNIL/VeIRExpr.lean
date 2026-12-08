module

public import Silmaril.Proofs.Machine.BNIL.VeIRSound
import Std.Data.String.ToNat
import all Silmaril.Proofs.Machine.BNIL.VeIRSound
import all Silmaril.Proofs.Machine.BNIL.VeIRBuilder
import all Silmaril.Proofs.Machine.BNIL.VeIRCFG
import all Silmaril.Proofs.Machine.BNIL.VeIRMemory

public section

namespace Silmaril.Proofs.Machine.BNIL.VeIRSound

open Silmaril.Machine.BNIL VeIRCore

/-- The allocated buffers, their addressing SSA definitions, and the hoisted
    constants. Local initialization bytes become defined on activation entry. -/
structure RuntimeFixed (setup : VeIR.Output) (layout : MemoryLayout)
    (slots firstLocalSlot traceCapacity : Nat) (st : VeIRCore.State) : Prop where
  constants : ConstantsLive setup st
  arenaBase : st.values["%arena"]? = some (.ptr ⟨.arena, 0⟩)
  arena : ∃ (a : Allocation), st.memory[Buffer.arena]? = some a ∧ a.elem = .i64 ∧ a.size = slots ∧
    ∀ (i : Nat), i < slots → a.cells[i]?.isSome
  slotPtrs : ∀ (i : Nat), i < slots → st.values[s!"%slot{i}"]? = some (.ptr ⟨.arena, i⟩)
  initBase : st.values["%local_init"]? = some (.ptr ⟨.localInit, 0⟩)
  localInit : ∃ (a : Allocation), st.memory[Buffer.localInit]? = some a ∧ a.elem = .i8 ∧ a.size = slots
  initPtrs : ∀ (i : Nat), firstLocalSlot ≤ i → i < slots →
    st.values[s!"%slot_init{i}"]? = some (.ptr ⟨.localInit, i⟩)
  traceBase : st.values["%trace"]? = some (.ptr ⟨.trace, 0⟩)
  trace : ∃ (a : Allocation), st.memory[Buffer.trace]? = some a ∧ a.elem = .i64 ∧ a.size = max 1 (traceCapacity * 3) ∧
    ∀ (i : Nat), i < traceCapacity * 3 → a.cells[i]?.isSome
  byteInitBase : st.values["%byte_init"]? = some (.ptr ⟨.byteInit, 0⟩)
  byteInit : ∃ (a : Allocation), st.memory[Buffer.byteInit]? = some a ∧ a.elem = .i8 ∧ a.size = max 1 layout.totalSize ∧
    ∀ (i : Nat), i < layout.totalSize → a.cells[i]?.isSome
  regions : ∀ (i : Nat) (r : MemRegion), layout.regions[i]? = some r →
    st.values[s!"%r{i}"]? = some (.ptr ⟨.region i, 0⟩) ∧
    ∃ (a : Allocation), st.memory[Buffer.region i]? = some a ∧ a.elem = .i8 ∧ a.size = r.size ∧
      ∀ (off : Nat), off < r.size → a.cells[off]?.isSome

/-- Agreement of the source byte map with each region and its portion of
    the parallel initialization allocation. -/
@[expose] def MemoryMatches (layout : MemoryLayout) (mem : Memory) (st : VeIRCore.State) : Prop :=
  ∀ (index : Nat) (region : MemRegion), layout.regions[index]? = some region →
    ∀ (off : Nat), off < region.size →
      let initOffset := (layout.regions.take index).foldl (fun n r => n + r.size) 0
      let byte := mem[region.base + off.toUInt64]?
      backingCell st .byteInit (initOffset + off) = some (truth byte.isSome) ∧
        ∀ b, byte = some b → backingCell st (.region index) off = some b.toUInt64

/-- The wire stores invocation indices while the source events store source
    tags. The trace pairs each source event with its invocation index. -/
@[expose] def TraceMatches (traceCapacity : Nat) (tr : Array (Nat × MemEvent)) (st : VeIRCore.State) : Prop :=
  tr.size ≤ traceCapacity ∧ backingCell st .arena VeIR.traceCountSlot = some tr.size.toUInt64 ∧
    ∀ (k invocation : Nat) (event : MemEvent), tr[k]? = some (invocation, event) →
      backingCell st .trace (3 * k) =
        some ((invocation.toUInt64 <<< 9) ||| ((event.op.code <<< 8) ||| event.width.toUInt64)) ∧
      backingCell st .trace (3 * k + 1) = some event.addr ∧ backingCell st .trace (3 * k + 2) = some event.value

/-- The init flag gives an optional local its meaning. The backing word is
    still defined by `RuntimeFixed` when the source local has no value. -/
@[expose] def SlotMatches (st : VeIRCore.State) (slot : Nat) (value : Option UInt64) : Prop :=
  backingCell st .localInit slot = some (truth value.isSome) ∧
  ∀ word, value = some word → backingCell st .arena slot = some word

@[expose] def LocalsMatch (st : VeIRCore.State) (base : Nat) (vars : Array (Option UInt64)) : Prop :=
  ∀ (slot : Nat) (value : Option UInt64), vars[slot]? = some value → SlotMatches st (base + slot) value

/-- Only keys in this activation's slice are read by expression lowering.
    Reserved runtime slots can also have cache entries in a body block. -/
@[expose] def CacheMatches (out : VeIR.Output) (st : VeIRCore.State) (base : Nat)
    (vars : Array (Option UInt64)) : Prop :=
  ∀ (slot : Nat) (value : Option UInt64) (ref : Ref), vars[slot]? = some value →
    out.localValues[base + slot]? = some ref → ∃ word, value = some word ∧ st.integer w64 ref = .ok word

/-- Preserve a typed lookup by preserving its raw SSA binding. -/
theorem veir_integer_of_value {st : VeIRCore.State} {ref : Ref} {w : Width} {word : UInt64}
    (typed : ref.ty = .int w) (bound : st.values[ref.name]? = some (.int w word)) :
    st.integer w ref = .ok word := by
  simp [VeIRCore.State.integer, VeIRCore.State.lookup, bound, typed, Value.ty, bind, Except.bind, pure, Except.pure]

theorem veir_integer_congr {st st' : VeIRCore.State} (ref : Ref) (w : Width)
    (same : st'.values[ref.name]? = st.values[ref.name]?) : st'.integer w ref = st.integer w ref := by
  unfold VeIRCore.State.integer VeIRCore.State.lookup
  rw [same]

theorem veir_pointer_of_value {st : VeIRCore.State} {name : String} {p : Pointer}
    (bound : st.values[name]? = some (.ptr p)) : st.pointer (VeIR.ptrRef name) = .ok p := by
  simp [VeIRCore.State.pointer, VeIRCore.State.lookup, VeIR.ptrRef, bound, Value.ty, bind, Except.bind,
    pure, Except.pure]

/-- Both pointer operands needed to read a local are live at every boundary
    satisfying the fixed runtime invariant. -/
theorem RuntimeFixed.localPointers {setup : VeIR.Output} {layout : MemoryLayout}
    {slots first cap : Nat} {st : VeIRCore.State} (fixed : RuntimeFixed setup layout slots first cap st)
    (slot : Nat) (start : first ≤ slot) (bound : slot < slots) :
    st.pointer (VeIR.ptrRef s!"%slot{slot}") = .ok ⟨.arena, slot⟩ ∧
    st.pointer (VeIR.ptrRef s!"%slot_init{slot}") = .ok ⟨.localInit, slot⟩ :=
  ⟨veir_pointer_of_value (fixed.slotPtrs slot bound), veir_pointer_of_value (fixed.initPtrs slot start bound)⟩

/-- Instantiating the source option determines the exact i8 flag load. -/
theorem veir_local_flag_eval {setup : VeIR.Output} {layout : MemoryLayout}
    {slots first cap : Nat} {st : VeIRCore.State} (fixed : RuntimeFixed setup layout slots first cap st)
    (slot : Nat) (start : first ≤ slot) (bound : slot < slots) (value : Option UInt64)
    (matching : SlotMatches st slot value) :
    evalOp st (.load .i8 (VeIR.ptrRef s!"%slot_init{slot}")) = .ok (.int w8 (truth value.isSome), st) := by
  obtain ⟨a, allocated, elem, size⟩ := fixed.localInit
  have h := veir_load_backingCell st _ .i8 .localInit slot a
    (fixed.localPointers slot start bound).2 allocated elem (size ▸ bound)
  simpa only [matching.1, Element.width] using h

/-- The guarded path can read this word directly while retaining arena identity. -/
theorem veir_local_word_eval {setup : VeIR.Output} {layout : MemoryLayout}
    {slots first cap : Nat} {st : VeIRCore.State} (fixed : RuntimeFixed setup layout slots first cap st)
    (slot : Nat) (bound : slot < slots) (word : UInt64) (matching : SlotMatches st slot (some word)) :
    evalOp st (.load .i64 (VeIR.ptrRef s!"%slot{slot}")) = .ok (.int w64 word, st) := by
  obtain ⟨a, allocated, elem, size, _⟩ := fixed.arena
  have h := veir_load_backingCell st _ .i64 .arena slot a
    (veir_pointer_of_value (fixed.slotPtrs slot bound)) allocated elem (size ▸ bound)
  simpa only [matching.2 word rfl, Element.width] using h

/-- The common context for relating emitted body blocks to the executable CFG. -/
structure BodyAssembly (setup body : VeIR.Output) (mod : VeIRModule) (blocks : Blocks) : Prop where
  header : 0 < setup.blocks.size
  assembly : VeIR.finishModule setup body mod.returnCount = .ok mod
  blockMap : buildBlockMap mod.blocks = .ok blocks

/-- Execution at the end of the already-emitted prefix of the active block.
    The remaining instructions and terminator come from the final CFG. -/
@[expose] def AtPoint (blocks : Blocks) (out : VeIR.Output) (frame : VeIRCore.Frame) : Prop :=
  ∃ draft, out.blocks[out.point]? = some draft ∧
    blocks[draft.label]? = some frame.block ∧ frame.index = draft.body.size

private def bindValue (st : VeIRCore.State) (name : String) (v : Value) : VeIRCore.State :=
  {st with values := st.values.insert name v}

private theorem lookup_bound_value (st : VeIRCore.State) (name : String) (value : Value) :
    (bindValue st name value).values[name]? = some value := by simp [bindValue]

/-- A successful read-only instruction at the active index adds just its SSA
    result. The footprint is usable with `ScopedSteps.lookup` when composing
    expression fragments. -/
theorem veir_readonly_bind_steps (blocks : Blocks) (returns : Nat) (frame : VeIRCore.Frame)
    (name : String) (op : Op) (value : Value)
    (atIndex : frame.block.body[frame.index]? = some (.bind name op))
    (evaluated : evalOp frame.state op = .ok (value, frame.state)) :
    ∃ after, ScopedSteps blocks returns (· = name) frame 1 after ∧
      after.block = frame.block ∧ after.index = frame.index + 1 ∧
      after.state.memory = frame.state.memory ∧ after.state.values[name]? = some value := by
  let after : VeIRCore.Frame := {frame with index := frame.index + 1, state := bindValue frame.state name value}
  have moved : step blocks returns frame = .ok (.next after) := by
    simp [step, atIndex, execInstruction, evaluated, after, bindValue, bind, Except.bind, pure, Except.pure]
  have scope : ∀ n ∈ stepDefinitions frame after, n = name := by
    simp [stepDefinitions, instructionDefinitions, atIndex]
  exact ⟨after, .next moved scope (.refl _), rfl, rfl, rfl, lookup_bound_value _ _ _⟩

/-- An operation appended by `inst` executes in the final block map at the
    index it was emitted. Earlier blocks or entry constants do not affect
    this index. -/
theorem veir_inst_steps {blocks : Blocks} {setup body : VeIR.Output} {mod : VeIRModule}
    (assembly : BodyAssembly setup body mod blocks) (s t : VeIR.Output)
    (frame : VeIRCore.Frame) (op : Op) (ref : Ref) (value : Value)
    (point : AtPoint blocks s frame) (extension : OutputExtends t body)
    (built : (VeIR.inst op).run s = .ok (ref, t))
    (evaluated : evalOp frame.state op = .ok (value, frame.state)) :
    ∃ after, ScopedSteps blocks mod.returnCount (· = ref.name) frame 1 after ∧ AtPoint blocks t after ∧
      after.state.memory = frame.state.memory ∧ after.state.values[ref.name]? = some value ∧ ref.ty = op.resultType := by
  obtain ⟨before, atBefore, mapped, index⟩ := point
  rw [veir_inst] at built
  cases Except.ok.inj built
  let next := {before with body := before.body.push (.bind s!"%v{s.nextName}" op)}
  have found : (s.blocks.modify s.point fun b => {b with body := b.body.push (.bind s!"%v{s.nextName}" op)})[s.point]? =
      some next := by simp [next, Array.getElem?_modify, atBefore]
  obtain ⟨target, targetMapped, _, immediate, _⟩ :=
    veir_finish_body_prefix _ _ _ mod mod.returnCount s.point next blocks assembly.header extension found
      assembly.assembly assembly.blockMap
  have same : target = frame.block := by
    change blocks[before.label]? = some target at targetMapped
    exact Option.some.inj (targetMapped.symm.trans mapped)
  have atIndex : frame.block.body[frame.index]? = some (.bind s!"%v{s.nextName}" op) := by
    rw [index, ← same]
    exact immediate before.body.size _ Array.getElem?_push_size
  obtain ⟨after, steps, kept, moved, memory, result⟩ :=
    veir_readonly_bind_steps blocks mod.returnCount frame _ _ _ atIndex evaluated
  refine ⟨after, steps, ⟨next, found, ?_, ?_⟩, memory, result, rfl⟩
  · change blocks[before.label]? = some after.block
    simpa only [kept] using mapped
  · rw [moved, index]
    exact (Array.size_push _).symm

private theorem checked_width (w : Width) : Width.checked w.bits = .ok w := by
  cases w with
  | mk bits positive bounded => simp [Width.checked, positive, bounded]

private def conversionOp (src dst : Width) (signed : Bool) (arg : Ref) : Op :=
  if dst.bits < src.bits then .trunc src dst arg else
    if signed then .sext src dst arg else .zext src dst arg

/-- A cast's requested signedness only affects widening. The payload after
    widening or truncation is canonical at the destination width. -/
@[expose] def convertedWord (src dst : Width) (signed : Bool) (word : UInt64) : UInt64 :=
  mask dst.bits (if signed && src.bits < dst.bits then signExtend src.bits word else word)

private theorem conversion_evaluates (st : VeIRCore.State) (src dst : Width) (signed : Bool)
    (arg : Ref) (word : UInt64) (read : st.integer src arg = .ok word)
    (canonical : word.toNat < 2^src.bits) (different : src.bits ≠ dst.bits) :
    evalOp st (conversionOp src dst signed arg) = .ok (.int dst (convertedWord src dst signed word), st) := by
  by_cases shrink : dst.bits < src.bits
  · have notGrow : ¬src.bits < dst.bits := by omega
    have castFound := veir_cast_sound st .trunc arg src dst word read canonical shrink
    simpa [conversionOp, convertedWord, shrink, notGrow] using castFound
  · have grow : src.bits < dst.bits := by omega
    cases signed with
    | false =>
      simpa [conversionOp, convertedWord, shrink] using veir_cast_sound st .zext arg src dst word read canonical grow
    | true =>
      simpa [conversionOp, convertedWord, shrink, grow] using veir_cast_sound st .sext arg src dst word read canonical grow

/-- Execute the actual width conversion emitted by `convert`. Equal widths
    perform zero steps. At unequal widths the single instruction is one of
    the checked casts and leaves all memory unchanged. -/
theorem veir_convert_steps {blocks : Blocks} {setup body : VeIR.Output} {mod : VeIRModule}
    (assembly : BodyAssembly setup body mod blocks) (s t : VeIR.Output) (frame : VeIRCore.Frame)
    (src dst : Width) (signed : Bool) (arg ref : Ref) (word : UInt64)
    (point : AtPoint blocks s frame) (extension : OutputExtends t body)
    (built : (VeIR.convert arg src.bits dst.bits signed).run s = .ok (ref, t))
    (read : frame.state.integer src arg = .ok word) (canonical : word.toNat < 2^src.bits) :
    ∃ fuel after,
      ScopedSteps blocks mod.returnCount (fun name => src.bits ≠ dst.bits ∧ name = ref.name) frame fuel after ∧
      AtPoint blocks t after ∧ after.state.memory = frame.state.memory ∧
      after.state.integer dst ref = .ok (convertedWord src dst signed word) := by
  by_cases same : src.bits = dst.bits
  · have eq : dst = src := by
      cases dst
      cases src
      congr
      exact same.symm
    subst dst
    have unchanged : (Except.ok (arg, s) : Except String _) = .ok (ref, t) := by
      simp only [VeIR.convert, beq_self_eq_true, ite_true, StateT.run_pure] at built
      exact built
    cases Except.ok.inj unchanged
    have wordEq : convertedWord src src signed word = word := by
      simp [convertedWord, veir_mask_small src word canonical]
    exact ⟨0, frame, .refl _, point, rfl, wordEq.symm ▸ read⟩
  · have emitted : (VeIR.inst (conversionOp src dst signed arg)).run s = .ok (ref, t) := by
      unfold VeIR.convert at built
      simp only [beq_iff_eq, same, ite_false, checked_width] at built
      exact built
    have evaluation := conversion_evaluates frame.state src dst signed arg word read canonical same
    obtain ⟨after, steps, atAfter, memory, bound, typed⟩ :=
      veir_inst_steps assembly s t frame _ ref _ point extension emitted evaluation
    have scope (name : String) (found : name = ref.name) : src.bits ≠ dst.bits ∧ name = ref.name := ⟨same, found⟩
    have enlarge {f g : VeIRCore.Frame} {n : Nat}
        (h : ScopedSteps blocks mod.returnCount (· = ref.name) f n g) :
        ScopedSteps blocks mod.returnCount (fun name => src.bits ≠ dst.bits ∧ name = ref.name) f n g := by
      induction h with
      | refl => exact .refl _
      | next ok names _ ih => exact .next ok (fun name mem => scope name (names name mem)) ih
    have refTy : ref.ty = .int dst := by
      rw [typed]
      simp only [conversionOp]
      split <;> try rfl
      split <;> rfl
    exact ⟨1, after, enlarge steps, atAfter, memory, veir_integer_of_value refTy bound⟩

/-- The literal case executes in place, using the masked integer already
    defined in the entry block. -/
theorem veir_literal_steps (blocks : Blocks) (returns : Nat) (s t setup : VeIR.Output)
    (frame : VeIRCore.Frame) (base bits : Nat) (payload : UInt64) (ref : Ref)
    (point : AtPoint blocks s frame) (pool : ConstantsDeclared s)
    (prefixConstants : t.constantDecls.toList <+: setup.constantDecls.toList)
    (live : ConstantsLive setup frame.state)
    (built : (VeIR.expression base (.literal bits payload)).run s = .ok (ref, t)) :
    ∃ w : Width, w.bits = bits ∧ ref.ty = .int w ∧
      ScopedSteps blocks returns (fun _ => False) frame 0 frame ∧ AtPoint blocks t frame ∧
      frame.state.integer w ref = .ok (mask bits payload) := by
  have liveHere : ConstantsLive t frame.state := by
    intro name width word declared
    exact live name width word (List.IsPrefix.subset prefixConstants declared)
  obtain ⟨sameBlocks, samePoint, w, width, typed, value⟩ :=
    veir_expression_literal_sound s t frame.state #[] base bits payload ref pool liveHere built
  obtain ⟨draft, found, lookup, index⟩ := point
  refine ⟨w, width, typed, .refl _, ⟨draft, ?_, lookup, index⟩, value⟩
  rw [sameBlocks, samePoint]
  exact found

/-- The cached-variable case reads a defined i64 source slot and executes only
    its declared width conversion. Every memory allocation is unchanged. -/
theorem veir_cached_variable_steps {blocks : Blocks} {setup body : VeIR.Output} {mod : VeIRModule}
    (assembly : BodyAssembly setup body mod blocks) (s t : VeIR.Output) (frame : VeIRCore.Frame)
    (base slot : Nat) (w : Width) (vars : Array (Option UInt64)) (value : Option UInt64) (arg ref : Ref)
    (point : AtPoint blocks s frame) (extension : OutputExtends t body)
    (source : vars[slot]? = some value) (hit : s.localValues[base + slot]? = some arg)
    (cache : CacheMatches s frame.state base vars)
    (built : (VeIR.expression base (.var w.bits slot)).run s = .ok (ref, t)) :
    ∃ fuel after word,
      ScopedSteps blocks mod.returnCount (fun name => 64 ≠ w.bits ∧ name = ref.name) frame fuel after ∧
      AtPoint blocks t after ∧ after.state.memory = frame.state.memory ∧
      eval vars (.var w.bits slot) = .ok word ∧ after.state.integer w ref = .ok word := by
  obtain ⟨word, defined, read⟩ := cache slot value arg source hit
  have convert : (VeIR.convert arg w64.bits w.bits false).run s = .ok (ref, t) := by
    rw [VeIR.expression, StateT.run_bind, veir_readLocal_cacheHit _ _ _ hit] at built
    exact built
  obtain ⟨fuel, after, steps, atAfter, memory, result⟩ :=
    veir_convert_steps assembly s t frame w64 w false arg ref word point extension convert read (UInt64.toNat_lt word)
  refine ⟨fuel, after, mask w.bits word, steps, atAfter, memory, ?_, result⟩
  rw [eval, source, defined]
  rfl

theorem ScopedSteps.monoWrites {blocks : Blocks} {returns fuel : Nat}
    {writes writes' : String → Prop} {first last : VeIRCore.Frame}
    (steps : ScopedSteps blocks returns writes first fuel last) (included : ∀ name, writes name → writes' name) :
    ScopedSteps blocks returns writes' first fuel last := by
  induction steps with
  | refl => exact .refl _
  | next ok allowed _ ih => exact .next ok (fun name present => included name (allowed name present)) ih

/-- Execute the load, equality test, and branch of a local initialization
    check. The write footprint lets the success block reuse cached values
    and the trap block reuse the frame's fixed pointers and constants. -/
theorem veir_local_guard_steps {setup : VeIR.Output} {layout : MemoryLayout}
    {slots first cap : Nat} (blocks : Blocks) (returns : Nat) (frame : VeIRCore.Frame)
    (fixed : RuntimeFixed setup layout slots first cap frame.state)
    (slot : Nat) (start : first ≤ slot) (bound : slot < slots) (value : Option UInt64)
    (matching : SlotMatches frame.state slot value) (one flag test : Ref) (ready : String) (dst : VeIRCore.Block)
    (flagTy : flag.ty = .int w8) (testTy : test.ty = .int w1)
    (distinct : flag.name ≠ one.name) (oneValue : frame.state.integer w8 one = .ok 1)
    (load : frame.block.body[frame.index]? = some (.bind flag.name (.load .i8 (VeIR.ptrRef s!"%slot_init{slot}"))))
    (testFlag : frame.block.body[frame.index + 1]? = some (.bind test.name (.icmp .eq w8 flag one)))
    (last : frame.block.body[frame.index + 2]? = none)
    (term : frame.block.term = .condBr test ⟨ready, []⟩ ⟨"trap", []⟩)
    (target : blocks[if value.isSome then ready else "trap"]? = some dst) (noArgs : dst.args = []) :
    ∃ st, ScopedSteps blocks returns (fun name => name = flag.name ∨ name = test.name) frame 3 ⟨dst, 0, st⟩ ∧
      st.memory = frame.state.memory := by
  let flagValue := truth value.isSome
  have flagEval := veir_local_flag_eval fixed slot start bound value matching
  obtain ⟨loaded, loadedSteps, block1, index1, memory1, rawFlag⟩ :=
    veir_readonly_bind_steps blocks returns frame flag.name _ (.int w8 flagValue) load flagEval
  have readFlag := veir_integer_of_value flagTy rawFlag
  have readOne : loaded.state.integer w8 one = .ok 1 :=
    (veir_integer_congr one w8 (loadedSteps.frame one.name (Ne.symm distinct))).trans oneValue
  have cmpValue : truth (evalPred .eq w8 flagValue 1) = flagValue := by cases value <;> rfl
  have cmpEval : evalOp loaded.state (.icmp .eq w8 flag one) = .ok (.int w1 flagValue, loaded.state) := by
    simp [evalOp, readFlag, readOne, cmpValue, bind, Except.bind, pure, Except.pure]
  have testFound : loaded.block.body[loaded.index]? = some (.bind test.name (.icmp .eq w8 flag one)) := by
    rwa [block1, index1]
  obtain ⟨tested, testedSteps, block2, index2, memory2, rawTest⟩ :=
    veir_readonly_bind_steps blocks returns loaded test.name _ (.int w1 flagValue) testFound cmpEval
  have readTest := veir_integer_of_value testTy rawTest
  have endOfBody : tested.block.body[tested.index]? = none := by
    simpa [block2, block1, index2, index1, Nat.add_assoc] using last
  have branchTerm : tested.block.term = .condBr test ⟨ready, []⟩ ⟨"trap", []⟩ := by rwa [block2, block1]
  have branch := veir_condBr_selected blocks returns tested test ⟨ready, []⟩ ⟨"trap", []⟩ flagValue
    endOfBody branchTerm readTest
  have selected : (if (flagValue != 0) = true then (⟨ready, []⟩ : Edge) else ⟨"trap", []⟩) =
      ⟨if value.isSome then ready else "trap", []⟩ := by cases value <;> rfl
  change _ = Except.map Step.next (transfer blocks tested.state _) at branch
  rw [selected, transfer_empty blocks tested.state _ dst target noArgs] at branch
  have noDefs (name : String) : name ∉ stepDefinitions tested ⟨dst, 0, tested.state⟩ := by
    simp [stepDefinitions, endOfBody, noArgs]
  have move : ScopedSteps blocks returns (fun name => name = flag.name ∨ name = test.name)
      tested 1 ⟨dst, 0, tested.state⟩ := .next branch (fun name mem => False.elim (noDefs name mem)) (.refl _)
  exact ⟨tested.state, (loadedSteps.monoWrites (fun _ => Or.inl)).trans
    ((testedSteps.monoWrites (fun _ => Or.inr)).trans move), memory2.trans memory1⟩

/-- A memory-preserving prefix preserves local agreement regardless of the
    SSA temporaries it binds. -/
theorem LocalsMatch.ofMemoryEq {before after : VeIRCore.State} {base : Nat} {vars : Array (Option UInt64)}
    (matching : LocalsMatch before base vars) (kept : after.memory = before.memory) : LocalsMatch after base vars := by
  intro slot value found
  have h := matching slot value found
  unfold SlotMatches backingCell at h ⊢
  simpa only [kept] using h

/-- Advance a typed cache through a fragment with the same cache table and
    a footprint disjoint from that cache's live references. -/
theorem CacheMatches.ofScopedSteps {blocks : Blocks} {returns fuel base : Nat} {vars : Array (Option UInt64)}
    {s t : VeIR.Output} {before after : VeIRCore.Frame} {writes : String → Prop}
    (cache : CacheMatches s before.state base vars) (same : t.localValues = s.localValues)
    (steps : ScopedSteps blocks returns writes before fuel after)
    (disjoint : ∀ (slot : Nat) (ref : Ref), s.localValues[slot]? = some ref → ¬writes ref.name) : CacheMatches t after.state base vars := by
  intro slot value ref found hit
  rw [same] at hit
  obtain ⟨word, defined, read⟩ := cache slot value ref found hit
  exact ⟨word, defined, (veir_integer_congr _ _ (steps.frame _ (disjoint _ _ hit))).trans read⟩

/-- Execute a lowered integer operation once its operands are live. The
    `evalBin` premise is the explicit side condition for LLVM shift safety. -/
theorem veir_bin_steps {blocks : Blocks} {setup body : VeIR.Output} {mod : VeIRModule}
    (assembly : BodyAssembly setup body mod blocks) (s t : VeIR.Output) (frame : VeIRCore.Frame)
    (op : BinOp) (w : Width) (a b ref : Ref) (left right result : UInt64)
    (point : AtPoint blocks s frame) (extension : OutputExtends t body)
    (built : (VeIR.bin op a b w.bits).run s = .ok (ref, t))
    (lhs : frame.state.integer w a = .ok left) (rhs : frame.state.integer w b = .ok right)
    (operated : evalBin op w left right = .ok result) :
    ∃ after, ScopedSteps blocks mod.returnCount (· = ref.name) frame 1 after ∧ AtPoint blocks t after ∧
      after.state.memory = frame.state.memory ∧ after.state.integer w ref = .ok result := by
  have emitted : (VeIR.inst (.binop op w a b)).run s = .ok (ref, t) := by
    unfold VeIR.bin at built
    rw [checked_width] at built
    exact built
  have executed : evalOp frame.state (.binop op w a b) = .ok (.int w result, frame.state) := by
    simp [evalOp, lhs, rhs, operated, bind, Except.bind, pure, Except.pure]
  obtain ⟨after, steps, reached, unchanged, bound, typed⟩ :=
    veir_inst_steps assembly s t frame _ ref _ point extension emitted executed
  exact ⟨after, steps, reached, unchanged, veir_integer_of_value typed bound⟩

/-- Execute the comparison emitted by `cmp`, with its canonical i1 result. -/
theorem veir_cmp_steps {blocks : Blocks} {setup body : VeIR.Output} {mod : VeIRModule}
    (assembly : BodyAssembly setup body mod blocks) (s t : VeIR.Output) (frame : VeIRCore.Frame)
    (pred : Pred) (w : Width) (a b ref : Ref) (left right : UInt64)
    (point : AtPoint blocks s frame) (extension : OutputExtends t body)
    (built : (VeIR.cmp pred a b w.bits).run s = .ok (ref, t))
    (lhs : frame.state.integer w a = .ok left) (rhs : frame.state.integer w b = .ok right) :
    ∃ after, ScopedSteps blocks mod.returnCount (· = ref.name) frame 1 after ∧ AtPoint blocks t after ∧
      after.state.memory = frame.state.memory ∧ after.state.integer w1 ref = .ok (truth (evalPred pred w left right)) := by
  have emitted : (VeIR.inst (.icmp pred w a b)).run s = .ok (ref, t) := by
    unfold VeIR.cmp at built
    rw [checked_width] at built
    exact built
  have executed : evalOp frame.state (.icmp pred w a b) = .ok (.int w1 (truth (evalPred pred w left right)), frame.state) := by
    simp [evalOp, lhs, rhs, bind, Except.bind, pure, Except.pure]
  obtain ⟨after, steps, reached, unchanged, bound, typed⟩ :=
    veir_inst_steps assembly s t frame _ ref _ point extension emitted executed
  exact ⟨after, steps, reached, unchanged, veir_integer_of_value typed bound⟩

/-- The shift fast path takes at most one cast and exactly one shift. The
    narrower count is provably too small to cause LLVM shift UB. -/
theorem veir_fast_shift_steps {blocks : Blocks} {setup body : VeIR.Output} {mod : VeIRModule}
    (assembly : BodyAssembly setup body mod blocks) (s t : VeIR.Output) (frame : VeIRCore.Frame)
    (op : Binary) (w rw : Width) (a count ref : Ref) (left right : UInt64)
    (point : AtPoint blocks s frame) (extension : OutputExtends t body)
    (openBlock : OpenPoint s)
    (built : (VeIR.emitShift (VeIR.opcode op) w.bits rw.bits a count).run s = .ok (ref, t))
    (kind : op = .shl ∨ op = .lshr ∨ op = .ashr) (fast : VeIR.shortShift rw.bits w.bits = true)
    (lhs : frame.state.integer w a = .ok left) (rhs : frame.state.integer rw count = .ok right)
    (canonical : right.toNat < 2^rw.bits)
    (kept : ∀ arg mid, (VeIR.convert count rw.bits w.bits).run s = .ok (arg, mid) →
      rw.bits ≠ w.bits → a.name ≠ arg.name) :
    ∃ fuel after, Steps blocks mod.returnCount frame fuel after ∧ AtPoint blocks t after ∧
      after.state.memory = frame.state.memory ∧ after.state.integer w ref = .ok (shift op w.bits left right) := by
  unfold VeIR.emitShift at built
  simp only [fast, ite_true, StateT.run_bind] at built
  obtain ⟨⟨arg, mid⟩, castRun, binRun⟩ := veir_except_bind_ok built
  obtain ⟨_, openAfter⟩ := openConvert count rw.bits w.bits false s arg mid openBlock castRun
  obtain ⟨addBin, _⟩ := openBin (VeIR.opcode op) a arg w.bits mid ref t openAfter binRun
  obtain ⟨_, afterCast, castSteps, atCast, castMemory, newCount⟩ :=
    veir_convert_steps assembly s mid frame rw w false count arg right point (addBin.trans extension) castRun rhs canonical
  have power : 2^rw.bits ≤ w.bits := by simpa [VeIR.shortShift, Nat.shiftLeft_eq] using (Bool.and_eq_true_iff.mp fast).2
  have countFits := Nat.lt_trans (Nat.lt_of_lt_of_le canonical power) (Nat.lt_two_pow_self (n := w.bits))
  have readCount : afterCast.state.integer w arg = .ok right := by
    simpa [convertedWord, veir_mask_small w right countFits] using newCount
  have keptLhs : afterCast.state.integer w a = .ok left := by
    apply (veir_integer_congr a w (castSteps.frame a.name ?_)).trans lhs
    rintro ⟨different, same⟩
    exact kept arg mid castRun different same
  have operated : evalBin (VeIR.opcode op) w left right = .ok (shift op w.bits left right) := by
    simpa only [veir_mask_small rw right canonical] using veir_shift_fast_sound op w rw left right kind fast
  obtain ⟨after, binSteps, reached, binMemory, result⟩ :=
    veir_bin_steps assembly mid t afterCast _ w a arg ref left right _ atCast extension binRun keptLhs readCount operated
  exact ⟨_, after, castSteps.steps.trans binSteps.steps, reached, binMemory.trans castMemory, result⟩

/-- A constant returned by the emitter is an entry-defined value. A local
    expression can use it without executing any body instructions. -/
theorem veir_constant_at_point (blocks : Blocks) (s t setup : VeIR.Output) (frame : VeIRCore.Frame)
    (width : Width) (payload : UInt64) (ref : Ref)
    (point : AtPoint blocks s frame) (pool : ConstantsDeclared s)
    (prefixConstants : t.constantDecls.toList <+: setup.constantDecls.toList)
    (live : ConstantsLive setup frame.state)
    (built : (VeIR.constant payload width.bits).run s = .ok (ref, t)) :
    AtPoint blocks t frame ∧ frame.state.integer width ref = .ok (mask width.bits payload) := by
  obtain ⟨sameBlocks, samePoint⟩ := veir_constant_blocks _ _ _ _ _ built
  obtain ⟨declared, indexed⟩ := veir_constant_declared _ _ _ _ _ pool built
  obtain ⟨w, bits, typed, inPool⟩ := declared _ _ _ indexed
  have wEq : w = width := by cases w; cases width; congr
  subst w
  have bindRef := live ref.name width (mask width.bits payload) (prefixConstants.subset inPool)
  have canonical := veir_mask_small width _ (veir_mask_bound width.bits payload)
  obtain ⟨draft, found, lookup, index⟩ := point
  refine ⟨⟨draft, ?_, lookup, index⟩, ?_⟩
  · rw [sameBlocks, samePoint]
    exact found
  · cases ref with
    | mk name typ =>
      change typ = .int width at typed
      subst typ
      simpa only [canonical] using bindRef

/-- Finish a compiled `word` after the expression prefix has provided its
    canonical result. This includes narrow values and the i64 identity case. -/
theorem veir_word_steps {blocks : Blocks} {setup body : VeIR.Output} {mod : VeIRModule}
    (assembly : BodyAssembly setup body mod blocks) (s mid t : VeIR.Output) (base : Nat)
    (e : Expr) (w : Width) (arg ref : Ref) (word : UInt64) (before afterExpr : VeIRCore.Frame)
    (exprFuel : Nat) (prefixSteps : Steps blocks mod.returnCount before exprFuel afterExpr)
    (point : AtPoint blocks mid afterExpr) (extension : OutputExtends t body)
    (prefixMemory : afterExpr.state.memory = before.state.memory) (width : w.bits = e.width)
    (evaluated : afterExpr.state.integer w arg = .ok word) (canonical : word.toNat < 2^w.bits)
    (emitted : (VeIR.expression base e).run s = .ok (arg, mid))
    (built : (VeIR.word base e).run s = .ok (ref, t)) :
    ∃ fuel after, Steps blocks mod.returnCount before fuel after ∧ AtPoint blocks t after ∧
      after.state.memory = before.state.memory ∧ after.state.integer w64 ref = .ok word := by
  rw [VeIR.word, StateT.run_bind, emitted, ← width] at built
  have cast : (VeIR.convert arg w.bits w64.bits false).run mid = .ok (ref, t) := built
  obtain ⟨_, after, steps, placed, kept, value⟩ :=
    veir_convert_steps assembly mid t afterExpr w w64 false arg ref word point extension cast evaluated canonical
  have full : convertedWord w w64 false word = word := by
    simpa [convertedWord] using veir_mask_small w64 word (UInt64.toNat_lt word)
  exact ⟨_, after, prefixSteps.trans steps.steps, placed, kept.trans prefixMemory, full ▸ value⟩

/-- A validated one-bit condition emits the expression itself. Taking this
    path adds no comparison and reuses the whole expression execution. -/
theorem veir_condition_steps {blocks : Blocks} {returns : Nat} (e : Expr) (base fuel : Nat)
    (s t : VeIR.Output) (arg ref : Ref) (start after : VeIRCore.Frame) (word : UInt64)
    (boolean : e.width = 1) (builtExpr : (VeIR.expression base e).run s = .ok (arg, t))
    (built : (VeIR.condition base e).run s = .ok (ref, t))
    (prefixSteps : Steps blocks returns start fuel after) (atEnd : AtPoint blocks t after)
    (result : after.state.integer w1 arg = .ok word) :
    Steps blocks returns start fuel after ∧ AtPoint blocks t after ∧ after.state.integer w1 ref = .ok word := by
  rw [VeIR.condition, StateT.run_bind, builtExpr, boolean] at built
  have equals : (Except.ok (arg, t) : Except String _) = .ok (ref, t) := built
  cases Except.ok.inj equals
  exact ⟨prefixSteps, atEnd, result⟩

/-- After the successful initialization guard, the local's backing word is
    still available through its original pointer. Its load cannot produce
    LLVM UB and only the three local-read SSA results enter the footprint. -/
theorem veir_defined_local_guarded_steps {setup : VeIR.Output} {layout : MemoryLayout}
    {slots first cap : Nat} (blocks : Blocks) (returns : Nat) (frame : VeIRCore.Frame)
    (fixed : RuntimeFixed setup layout slots first cap frame.state)
    (slot : Nat) (start : first ≤ slot) (bound : slot < slots) (word : UInt64)
    (matching : SlotMatches frame.state slot (some word)) (one flag test ref : Ref)
    (ready : String) (dst : VeIRCore.Block)
    (flagTy : flag.ty = .int w8) (testTy : test.ty = .int w1) (refTy : ref.ty = .int w64)
    (onePreserved : flag.name ≠ one.name) (oneValue : frame.state.integer w8 one = .ok 1)
    (pointerPreserved : s!"%slot{slot}" ≠ flag.name ∧ s!"%slot{slot}" ≠ test.name)
    (load : frame.block.body[frame.index]? = some (.bind flag.name (.load .i8 (VeIR.ptrRef s!"%slot_init{slot}"))))
    (cmp : frame.block.body[frame.index + 1]? = some (.bind test.name (.icmp .eq w8 flag one)))
    (last : frame.block.body[frame.index + 2]? = none)
    (term : frame.block.term = .condBr test ⟨ready, []⟩ ⟨"trap", []⟩)
    (target : blocks[ready]? = some dst) (noArgs : dst.args = [])
    (data : dst.body[0]? = some (.bind ref.name (.load .i64 (VeIR.ptrRef s!"%slot{slot}")))) :
    ∃ after, ScopedSteps blocks returns (fun name => name = flag.name ∨ name = test.name ∨ name = ref.name)
      frame 4 after ∧ after.block = dst ∧ after.index = 1 ∧
      after.state.memory = frame.state.memory ∧ after.state.integer w64 ref = .ok word := by
  obtain ⟨readyState, guard, memSame⟩ := veir_local_guard_steps blocks returns frame fixed slot start bound (some word)
    matching one flag test ready dst flagTy testTy onePreserved oneValue load cmp last term target noArgs
  obtain ⟨a, arena, elem, size, _⟩ := fixed.arena
  have ptr : readyState.pointer (VeIR.ptrRef s!"%slot{slot}") = .ok ⟨.arena, slot⟩ := by
    apply veir_pointer_of_value
    rw [guard.frame _ (fun h => h.elim pointerPreserved.1 pointerPreserved.2)]
    exact fixed.slotPtrs slot bound
  have laterArena : readyState.memory[Buffer.arena]? = some a := by rwa [memSame]
  have cell : backingCell readyState .arena slot = some word := by
    unfold backingCell
    rw [memSame]
    exact matching.2 word rfl
  have dataEval : evalOp readyState (.load .i64 (VeIR.ptrRef s!"%slot{slot}")) = .ok (.int w64 word, readyState) := by
    simpa only [cell, Element.width] using
      veir_load_backingCell readyState _ .i64 .arena slot a ptr laterArena elem (size ▸ bound)
  obtain ⟨after, read, inBlock, atOne, memory, raw⟩ :=
    veir_readonly_bind_steps blocks returns ⟨dst, 0, readyState⟩ ref.name _ _ data dataEval
  refine ⟨after, ?_, inBlock, atOne, memory.trans memSame, veir_integer_of_value refTy raw⟩
  exact (guard.monoWrites (fun _ h => h.elim Or.inl (Or.inr ∘ Or.inl))).trans
    (read.monoWrites (fun _ => Or.inr ∘ Or.inr))

/-- A compiler-generated branch with a single result argument transfers
    precisely that value to the join. This is the selected arm's join step
    for BNIL `select`. -/
theorem veir_single_argument_join_steps (blocks : Blocks) (returns : Nat) (frame : VeIRCore.Frame)
    (label : String) (join : VeIRCore.Block) (w : Width) (arg result : Ref) (word : UInt64)
    (endOfBody : frame.block.body[frame.index]? = none)
    (branch : frame.block.term = .br ⟨label, [arg]⟩)
    (target : blocks[label]? = some join) (args : join.args = [result])
    (operand : frame.state.lookup arg = .ok (.int w word)) (typed : result.ty = .int w) :
    ∃ after, ScopedSteps blocks returns (· = result.name) frame 1 after ∧ after.block = join ∧
      after.index = 0 ∧ after.state.memory = frame.state.memory ∧ after.state.integer w result = .ok word := by
  let after : VeIRCore.Frame := ⟨join, 0, bindValue frame.state result.name (.int w word)⟩
  have transferred : transfer blocks frame.state ⟨label, [arg]⟩ = .ok after := by
    simp [transfer, target, args, operand, typed, Value.ty, after, bindValue, bind, Except.bind, pure, Except.pure]
  have moved : step blocks returns frame = .ok (.next after) := by
    simp [step, endOfBody, branch, transferred, bind, Except.bind, pure, Except.pure]
  have footprint : ∀ name ∈ stepDefinitions frame after, name = result.name := by
    simp [stepDefinitions, endOfBody, after, args]
  exact ⟨after, .next moved footprint (.refl _), rfl, rfl, rfl,
    veir_integer_of_value typed (lookup_bound_value _ _ _)⟩

/-- Resolve only the successor selected by the live i1 condition. Neither
    instructions nor operands from the untaken select arm are evaluated. -/
theorem veir_condBranch_steps {blocks : Blocks} {setup body : VeIR.Output} {mod : VeIRModule}
    (assembly : BodyAssembly setup body mod blocks) (s t : VeIR.Output) (frame : VeIRCore.Frame)
    (point : AtPoint blocks s frame) (extension : OutputExtends t body)
    (cond : Ref) (yes no : String) (bit : UInt64) (target : VeIRCore.Block)
    (built : (VeIR.condBranch cond yes no).run s = .ok ((), t))
    (condition : frame.state.integer w1 cond = .ok bit)
    (selected : blocks[if bit != 0 then yes else no]? = some target) (noArgs : target.args = []) :
    ScopedSteps blocks mod.returnCount (fun _ => False) frame 1 ⟨target, 0, frame.state⟩ := by
  obtain ⟨before, found, inMap, index⟩ := point
  cases Except.ok.inj built
  let closed : VeIR.DraftBlock := {before with term := some (.condBr cond ⟨yes, []⟩ ⟨no, []⟩)}
  have after : (s.blocks.modify s.point fun b => {b with term := closed.term})[s.point]? = some closed := by
    simp [closed, Array.getElem?_modify, found]
  obtain ⟨lowered, resolved, _, _, blockEq⟩ := veir_finish_body_prefix _ setup body mod mod.returnCount s.point
    closed blocks assembly.header extension after assembly.assembly assembly.blockMap
  have same : lowered = frame.block := Option.some.inj (resolved.symm.trans inMap)
  have compiled : frame.block = ⟨before.label, before.args, before.body, .condBr cond ⟨yes, []⟩ ⟨no, []⟩⟩ :=
    same ▸ blockEq _ rfl
  have last : frame.block.body[frame.index]? = none := by rw [compiled, index]; simp
  have moved := veir_condBr_selected blocks mod.returnCount frame cond ⟨yes, []⟩ ⟨no, []⟩ bit
    last (by rw [compiled]) condition
  have edge : (if (bit != 0) = true then (⟨yes, []⟩ : Edge) else ⟨no, []⟩) =
      ⟨if bit != 0 then yes else no, []⟩ := by split <;> simp_all
  change _ = Except.map Step.next (transfer blocks frame.state _) at moved
  rw [edge, transfer_empty blocks frame.state _ target selected noArgs] at moved
  refine .next moved ?_ (.refl _)
  simp [stepDefinitions, last, noArgs]

/-- The fixed SSA names in the expression frame. This includes the header's
    hoisted constants and the pointers for each live allocation. -/
@[expose] def RuntimeName (setup : VeIR.Output) (layout : MemoryLayout) (slots first : Nat) (name : String) : Prop :=
  name ∈ ["%arena", "%local_init", "%trace", "%byte_init"] ∨
  (∃ (i : Nat), i < slots ∧ name = s!"%slot{i}") ∨
  (∃ (i : Nat), first ≤ i ∧ i < slots ∧ name = s!"%slot_init{i}") ∨
  (∃ (i : Nat), i < layout.regions.length ∧ name = s!"%r{i}") ∨
  ∃ (w : Width) (word : UInt64), Instruction.bind name (.const w word) ∈ setup.constantDecls.toList

/-- A memory-preserving fragment whose SSA writes avoid fixed names
    retains all runtime allocations, pointers, and constants. -/
theorem RuntimeFixed.ofScopedSteps {setup : VeIR.Output} {layout : MemoryLayout} {slots first cap : Nat}
    {blocks : Blocks} {returns fuel : Nat} {before after : VeIRCore.Frame} {writes : String → Prop}
    (fixed : RuntimeFixed setup layout slots first cap before.state)
    (memory : after.state.memory = before.state.memory)
    (steps : ScopedSteps blocks returns writes before fuel after)
    (disjoint : ∀ name, RuntimeName setup layout slots first name → ¬writes name) :
    RuntimeFixed setup layout slots first cap after.state := by
  have keep (name : String) (required : RuntimeName setup layout slots first name) :
      after.state.values[name]? = before.state.values[name]? := steps.frame name (disjoint name required)
  have base (name : String) (required : name ∈ ["%arena", "%local_init", "%trace", "%byte_init"]) :=
    keep name (.inl required)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro name w word declared
    exact (veir_integer_congr _ w (keep name (.inr (.inr (.inr (.inr ⟨w, word, declared⟩)))))).trans
      (fixed.constants name w word declared)
  · rw [base _ (by simp)]; exact fixed.arenaBase
  · rw [memory]; exact fixed.arena
  · intro slot bound
    rw [keep _ (.inr (.inl ⟨slot, bound, rfl⟩))]
    exact fixed.slotPtrs slot bound
  · rw [base _ (by simp)]; exact fixed.initBase
  · rw [memory]; exact fixed.localInit
  · intro slot start bound
    rw [keep _ (.inr (.inr (.inl ⟨slot, start, bound, rfl⟩)))]
    exact fixed.initPtrs slot start bound
  · rw [base _ (by simp)]; exact fixed.traceBase
  · rw [memory]; exact fixed.trace
  · rw [base _ (by simp)]; exact fixed.byteInitBase
  · rw [memory]; exact fixed.byteInit
  · intro i r found
    have bound := (List.getElem?_eq_some_iff.mp found).1
    rw [keep _ (.inr (.inr (.inr (.inl ⟨i, bound, rfl⟩)))), memory]
    exact fixed.regions i r found

private theorem guard_emission (s t : VeIR.Output) (ptr : Ref) (before : VeIR.DraftBlock)
    (pool : ConstantsDeclared s) (current : s.blocks[s.point]? = some before)
    (built : (VeIR.requireInitialized ptr).run s = .ok ((), t)) :
    ∃ (flag one test : Ref) (label : String),
      flag.ty = .int w8 ∧ test.ty = .int w1 ∧ t.point ≠ s.point ∧
      one.ty = .int w8 ∧ Instruction.bind one.name (.const w8 1) ∈ t.constantDecls.toList ∧
      flag.name.toList[1]? = some 'v' ∧ test.name.toList[1]? = some 'v' ∧
      t.blocks[s.point]? = some {before with
        body := before.body.push (.bind flag.name (.load .i8 ptr)) |>.push (.bind test.name (.icmp .eq w8 flag one))
        term := some (.condBr test ⟨label, []⟩ ⟨"trap", []⟩)} ∧
      t.blocks[t.point]? = some ⟨label, [], #[], none⟩ := by
  unfold VeIR.requireInitialized VeIR.load at built
  simp only [StateT.run_bind] at built
  obtain ⟨⟨flag, loaded⟩, loadRun, rest⟩ := veir_except_bind_ok built
  obtain ⟨⟨one, withOne⟩, oneRun, rest⟩ := veir_except_bind_ok rest
  have cmp : VeIR.cmp .eq flag one 8 = VeIR.inst (.icmp .eq w8 flag one) := rfl
  rw [cmp] at rest
  obtain ⟨⟨test, tested⟩, testRun, rest⟩ := veir_except_bind_ok rest
  obtain ⟨⟨label, named⟩, nameRun, rest⟩ := veir_except_bind_ok rest
  obtain ⟨⟨_, terminated⟩, closeRun, opened⟩ := veir_except_bind_ok rest
  obtain ⟨lp, flagType, loadBody⟩ := veir_instance_current_block _ _ _ _ _ current loadRun
  obtain ⟨ob, op⟩ := veir_constant_blocks _ _ _ _ _ oneRun
  have loadInPlace : withOne.blocks[withOne.point]? =
      some {before with body := before.body.push (.bind flag.name (.load .i8 ptr))} := by
    rwa [ob, op]
  obtain ⟨tp, testType, testBody⟩ := veir_instance_current_block _ _ _ _ _ loadInPlace testRun
  have loadConstantFields : loaded.constantDecls = s.constantDecls ∧ loaded.constants = s.constants := by
    rw [veir_inst] at loadRun
    cases Except.ok.inj loadRun
    exact ⟨rfl, rfl⟩
  have loadedPool : ConstantsDeclared loaded := by
    intro bits n entry read
    rw [loadConstantFields.1]
    exact pool bits n entry (loadConstantFields.2 ▸ read)
  obtain ⟨newPool, oneIndexed⟩ := veir_constant_declared _ _ _ _ _ loadedPool oneRun
  obtain ⟨w, bits, oneType, decl⟩ := newPool _ _ _ oneIndexed
  have w8Eq : w = w8 := by cases w; cases bits; rfl
  subst w
  have testedConsts : tested.constantDecls = withOne.constantDecls := by
    rw [veir_inst] at testRun
    cases Except.ok.inj testRun
    rfl
  have flagName : flag.name.toList[1]? = some 'v' := by
    rw [veir_inst] at loadRun
    cases Except.ok.inj loadRun
    simp [String.toList_append, show (toString "%v").toList = ['%', 'v'] from by decide]
  have testName : test.name.toList[1]? = some 'v' := by
    rw [veir_inst] at testRun
    cases Except.ok.inj testRun
    simp [String.toList_append, show (toString "%v").toList = ['%', 'v'] from by decide]
  rw [veir_fresh] at nameRun
  cases Except.ok.inj nameRun
  cases Except.ok.inj closeRun
  cases Except.ok.inj opened
  have bound : tested.point < tested.blocks.size := by
    by_cases h : tested.point < tested.blocks.size
    · exact h
    · rw [Array.getElem?_eq_none (Nat.le_of_not_gt h)] at testBody
      cases testBody
  have samePoint : tested.point = s.point := tp.trans (op.trans lp)
  refine ⟨flag, one, test, s!"initialized{tested.nextName}", flagType, testType, ?_, oneType, ?_, flagName, testName, ?_, ?_⟩
  · change (tested.blocks.modify _ _).size ≠ s.point
    rw [Array.size_modify, ← samePoint]
    omega
  · change _ ∈ tested.constantDecls.toList
    rw [testedConsts]
    exact decl
  · rw [← samePoint]
    change ((tested.blocks.modify tested.point _).push _)[tested.point]? = _
    rw [Array.getElem?_push_lt (by simpa using bound), ← Array.getElem?_eq_getElem (by simpa using bound)]
    simp [Array.getElem?_modify, testBody]
  · exact Array.getElem?_push_size

private theorem uncached_read_emission (s t : VeIR.Output) (slot : Nat) (r : Ref)
    (pool : ConstantsDeclared s) (before : VeIR.DraftBlock) (current : s.blocks[s.point]? = some before)
    (uncached : s.localValues[slot]? = none) (localSlot : s.firstLocalSlot ≤ slot)
    (built : (VeIR.readLocal slot).run s = .ok (r, t)) :
    ∃ (flag one test : Ref) (label : String),
      flag.ty = .int w8 ∧ test.ty = .int w1 ∧ r.ty = .int w64 ∧ t.point ≠ s.point ∧
      one.ty = .int w8 ∧ Instruction.bind one.name (.const w8 1) ∈ t.constantDecls.toList ∧
      flag.name.toList[1]? = some 'v' ∧ test.name.toList[1]? = some 'v' ∧ r.name.toList[1]? = some 'v' ∧
      t.blocks[s.point]? = some {before with
        body := before.body.push (.bind flag.name (.load .i8 (VeIR.ptrRef s!"%slot_init{slot}")))
          |>.push (.bind test.name (.icmp .eq w8 flag one))
        term := some (.condBr test ⟨label, []⟩ ⟨"trap", []⟩)} ∧
      t.blocks[t.point]? = some ⟨label, [], #[.bind r.name (.load .i64 (VeIR.ptrRef s!"%slot{slot}"))], none⟩ ∧
      t.localValues = s.localValues.insert slot r := by
  unfold VeIR.readLocal at built
  rw [StateT.run_bind, StateT.run_get] at built
  simp only [pure_bind, uncached] at built
  rw [StateT.run_bind, StateT.run_get] at built
  simp only [pure_bind, ge_iff_le, localSlot, ite_true] at built
  rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind] at built
  obtain ⟨⟨_, checked⟩, guard, rest⟩ := veir_except_bind_ok built
  obtain ⟨flag, one, test, label, htFlag, htTest, points, oneType, oneDecl, flagName, testName, old, ready⟩ :=
    guard_emission s checked _ before pool current guard
  simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure] at rest
  change ((VeIR.load (VeIR.ptrRef s!"%slot{slot}")).run {checked with localValues := s.localValues} >>= _) = _ at rest
  obtain ⟨⟨loaded, written⟩, loadRun, final⟩ := veir_except_bind_ok rest
  have readyAtLoad : ({checked with localValues := s.localValues} : VeIR.Output).blocks[checked.point]? =
      some ⟨label, [], #[], none⟩ := ready
  obtain ⟨samePoint, typed, afterLoad⟩ := veir_instance_current_block _ _ _ _ _ readyAtLoad loadRun
  unfold VeIR.load at loadRun
  rw [veir_inst] at loadRun
  cases Except.ok.inj loadRun
  cases Except.ok.inj final
  refine ⟨flag, one, test, label, htFlag, htTest, typed, points, oneType, oneDecl, flagName, testName,
    ?_, ?_, afterLoad, rfl⟩
  · simp [String.toList_append, show (toString "%v").toList = ['%', 'v'] from by decide]
  · simpa [Array.getElem?_modify, points] using old

/-- An uncached read executes the emitted initialization guard and, for a
    defined slot, the emitted word load. The undefined case reaches the
    application's trap block without loading the slot's backing word. -/
theorem veir_uncached_local_steps {blocks : Blocks} {setup body : VeIR.Output} {mod : VeIRModule}
    (assembly : BodyAssembly setup body mod blocks) (s t : VeIR.Output) (frame : VeIRCore.Frame)
    (layout : MemoryLayout) (slots first cap slot : Nat) (ref : Ref) (value : Option UInt64)
    (point : AtPoint blocks s frame) (extension : OutputExtends t body)
    (pool : ConstantsDeclared s) (constantPrefix : t.constantDecls.toList <+: setup.constantDecls.toList)
    (fixed : RuntimeFixed setup layout slots first cap frame.state)
    (names : ∀ name, RuntimeName setup layout slots first name → name.toList[1]? ≠ some 'v')
    (matching : SlotMatches frame.state slot value) (start : first ≤ slot) (bound : slot < slots)
    (localSlot : s.firstLocalSlot ≤ slot) (uncached : s.localValues[slot]? = none)
    (built : (VeIR.readLocal slot).run s = .ok (ref, t))
    (trap : VeIRCore.Block) (trapTarget : blocks["trap"]? = some trap) (trapArgs : trap.args = []) :
    ∃ fuel after, Steps blocks mod.returnCount frame fuel after ∧ after.state.memory = frame.state.memory ∧
      RuntimeFixed setup layout slots first cap after.state ∧
      (match value with
      | none => after.block = trap ∧ after.index = 0
      | some word => AtPoint blocks t after ∧ after.state.integer w64 ref = .ok word ∧
          t.localValues = s.localValues.insert slot ref) := by
  obtain ⟨before, found, inMap, index⟩ := point
  obtain ⟨flag, one, test, ready, flagTy, testTy, refTy, _, oneTy, oneDecl,
    flagName, testName, loadName, guard, success, cached⟩ :=
    uncached_read_emission s t slot ref pool before found uncached localSlot built
  obtain ⟨guardBlock, guardMap, _, _, guardEq⟩ :=
    veir_finish_body_prefix t setup body mod mod.returnCount s.point _ blocks assembly.header extension guard
      assembly.assembly assembly.blockMap
  have atGuard : guardBlock = frame.block := Option.some.inj (guardMap.symm.trans inMap)
  have closed := guardEq _ rfl
  rw [atGuard] at closed
  have load : frame.block.body[frame.index]? = some (.bind flag.name (.load .i8 (VeIR.ptrRef s!"%slot_init{slot}"))) := by
    rw [closed, index]
    simp [Array.getElem?_push_lt]
  have cmp : frame.block.body[frame.index + 1]? = some (.bind test.name (.icmp .eq w8 flag one)) := by
    rw [closed, index]
    simpa only [Array.size_push] using
      (Array.getElem?_push_size (xs := before.body.push (.bind flag.name (.load .i8 (VeIR.ptrRef s!"%slot_init{slot}"))))
        (x := .bind test.name (.icmp .eq w8 flag one)))
  have last : frame.block.body[frame.index + 2]? = none := by
    rw [closed, index]
    simp [Nat.add_assoc]
  have term : frame.block.term = .condBr test ⟨ready, []⟩ ⟨"trap", []⟩ := by rw [closed]
  have inHeader := constantPrefix.subset oneDecl
  have oneValue : frame.state.integer w8 one = .ok 1 := by
    have read := fixed.constants one.name w8 1 inHeader
    cases one with
    | mk _ _ =>
      cases oneTy
      exact read
  have onePreserved : flag.name ≠ one.name := by
    intro same
    exact names _ (.inr (.inr (.inr (.inr ⟨w8, 1, inHeader⟩)))) (same ▸ flagName)
  have pointerPreserved : s!"%slot{slot}" ≠ flag.name ∧ s!"%slot{slot}" ≠ test.name := by
    constructor <;> intro same
    · exact names _ (.inr (.inl ⟨slot, bound, rfl⟩)) (same.symm ▸ flagName)
    · exact names _ (.inr (.inl ⟨slot, bound, rfl⟩)) (same.symm ▸ testName)
  cases value with
  | none =>
    obtain ⟨out, steps, memory⟩ := veir_local_guard_steps blocks mod.returnCount frame fixed slot start bound none
      matching one flag test ready trap flagTy testTy onePreserved oneValue load cmp last term trapTarget trapArgs
    have preserve (name : String) (required : RuntimeName setup layout slots first name) :
        ¬ (name = flag.name ∨ name = test.name) := by
      rintro (same | same)
      · exact names _ required (same.symm ▸ flagName)
      · exact names _ required (same.symm ▸ testName)
    exact ⟨3, ⟨trap, 0, out⟩, steps.steps, memory, fixed.ofScopedSteps memory steps preserve, rfl, rfl⟩
  | some word =>
    obtain ⟨readyBlock, mapped, noArgs, atReady, _⟩ :=
      veir_finish_body_prefix t setup body mod mod.returnCount t.point _ blocks assembly.header extension success
        assembly.assembly assembly.blockMap
    have data := atReady 0 _ rfl
    obtain ⟨after, steps, blockEq, next, memory, result⟩ := veir_defined_local_guarded_steps blocks mod.returnCount
      frame fixed slot start bound word matching one flag test ref ready readyBlock flagTy testTy refTy
        onePreserved oneValue pointerPreserved load cmp last term mapped noArgs data
    have preserve (name : String) (required : RuntimeName setup layout slots first name) :
        ¬ (name = flag.name ∨ name = test.name ∨ name = ref.name) := by
      rintro (same | same | same)
      · exact names _ required (same.symm ▸ flagName)
      · exact names _ required (same.symm ▸ testName)
      · exact names _ required (same.symm ▸ loadName)
    refine ⟨4, after, steps.steps, memory, fixed.ofScopedSteps memory steps preserve,
      ⟨_, success, ?_, next⟩, result, cached⟩
    simpa only [blockEq] using mapped

private theorem convert_writes_v (s t : VeIR.Output) (src dst : Width) (arg ref : Ref) (signed : Bool)
    (built : (VeIR.convert arg src.bits dst.bits signed).run s = .ok (ref, t)) (names : src.bits ≠ dst.bits) :
    ref.name.toList[1]? = some 'v' := by
  have emitted : (VeIR.inst (conversionOp src dst signed arg)).run s = .ok (ref, t) := by
    unfold VeIR.convert at built
    simp only [beq_iff_eq, names, ite_false, checked_width] at built
    exact built
  rw [veir_inst] at emitted
  cases Except.ok.inj emitted
  simp [String.toList_append, show (toString "%v").toList = ['%', 'v'] from by decide]

/-- The entire uncached-variable expression, including the width projection.
    A source undefined-local error reaches `trap` before the width conversion. -/
theorem veir_uncached_variable_steps {blocks : Blocks} {setup body : VeIR.Output} {mod : VeIRModule}
    (assembly : BodyAssembly setup body mod blocks) (s t : VeIR.Output) (frame : VeIRCore.Frame)
    (layout : MemoryLayout) (slots first cap base slot : Nat) (w : Width) (ref : Ref)
    (vars : Array (Option UInt64)) (value : Option UInt64) (source : vars[slot]? = some value)
    (point : AtPoint blocks s frame) (openBlock : OpenPoint s) (extension : OutputExtends t body)
    (pool : ConstantsDeclared s) (constantPrefix : t.constantDecls.toList <+: setup.constantDecls.toList)
    (fixed : RuntimeFixed setup layout slots first cap frame.state)
    (names : ∀ name, RuntimeName setup layout slots first name → name.toList[1]? ≠ some 'v')
    (matching : LocalsMatch frame.state base vars) (start : first ≤ base + slot) (bound : base + slot < slots)
    (localSlot : s.firstLocalSlot ≤ base + slot) (uncached : s.localValues[base + slot]? = none)
    (built : (VeIR.expression base (.var w.bits slot)).run s = .ok (ref, t))
    (trap : VeIRCore.Block) (trapTarget : blocks["trap"]? = some trap) (trapArgs : trap.args = []) :
    ∃ fuel after, Steps blocks mod.returnCount frame fuel after ∧ after.state.memory = frame.state.memory ∧
      RuntimeFixed setup layout slots first cap after.state ∧
      (match eval vars (.var w.bits slot) with
      | .error _ => after.block = trap ∧ after.index = 0
      | .ok word => AtPoint blocks t after ∧ after.state.integer w ref = .ok word) := by
  rw [VeIR.expression, StateT.run_bind] at built
  obtain ⟨⟨arg, mid⟩, load, convert⟩ := veir_except_bind_ok built
  have cast : (VeIR.convert arg w64.bits w.bits false).run mid = .ok (ref, t) := convert
  obtain ⟨_, openMid⟩ := openReadLocal (base + slot) s arg mid openBlock load
  obtain ⟨extendsMid, _⟩ := openConvert arg w64.bits w.bits false mid ref t openMid cast
  obtain ⟨fuel, after, steps, memSame, afterFixed, outcome⟩ := veir_uncached_local_steps assembly s mid frame
    layout slots first cap (base + slot) arg value point (extendsMid.trans extension) pool
    (extendsMid.constants.trans constantPrefix) fixed names (matching slot value source)
    start bound localSlot uncached load trap trapTarget trapArgs
  rw [eval, source]
  cases value with
  | none => exact ⟨fuel, after, steps, memSame, afterFixed, outcome⟩
  | some word =>
    obtain ⟨atLoad, read, _⟩ := outcome
    obtain ⟨_, done, projected, atEnd, same, result⟩ := veir_convert_steps assembly mid t after w64 w false arg ref
      word atLoad extension cast read (UInt64.toNat_lt word)
    have preserve (name : String) (need : RuntimeName setup layout slots first name) :
        ¬ (w64.bits ≠ w.bits ∧ name = ref.name) := by
      rintro ⟨different, rfl⟩
      exact names _ need (convert_writes_v mid t w64 w arg ref false cast different)
    exact ⟨_, done, steps.trans projected.steps, same.trans memSame, afterFixed.ofScopedSteps same projected preserve,
      atEnd, result⟩

private theorem mask_same_width_signExtend (bits : Nat) (value : UInt64) :
    mask bits (signExtend bits value) = mask bits value := by
  unfold signExtend
  split
  · let m : UInt64 := (2^bits - 1).toUInt64
    change (value ||| ~~~(~~~(0 : UInt64) &&& m)) &&& m = value &&& m
    apply UInt64.toBitVec_inj.mp
    simp only [UInt64.toBitVec_and, UInt64.toBitVec_or, UInt64.toBitVec_not, UInt64.toBitVec_zero]
    change (value.toBitVec ||| ~~~(BitVec.allOnes 64 &&& m.toBitVec)) &&& m.toBitVec = value.toBitVec &&& m.toBitVec
    rw [BitVec.allOnes_and, BitVec.and_or_distrib_right, BitVec.and_comm (~~~m.toBitVec) m.toBitVec]
    simp
  · rfl

private theorem cast_result (kind : Cast) (src dst : Width) (word : UInt64)
    (extension : kind = .sext → src.bits ≤ dst.bits) : convertedWord src dst (kind == .sext) word =
    mask dst.bits (if kind == .sext then signExtend src.bits word else word) := by
  cases kind with
  | zext => rfl
  | trunc => rfl
  | sext =>
    by_cases grow : src.bits < dst.bits
    · simp [convertedWord, grow]
    · have same : dst.bits = src.bits := by have := extension rfl; omega
      simp [convertedWord, same, mask_same_width_signExtend, show (Cast.sext == Cast.sext) = true from rfl]

/-- Finish the emitted source cast once the operand expression has executed.
    This includes a same-width sign extension, which is a no-op at that width. -/
theorem veir_cast_after_operand_steps {blocks : Blocks} {setup body : VeIR.Output} {mod : VeIRModule}
    (assembly : BodyAssembly setup body mod blocks) (s mid t : VeIR.Output) (frame : VeIRCore.Frame)
    (base : Nat) (kind : Cast) (expr : Expr) (src dst : Width) (arg result : Ref) (word : UInt64)
    (point : AtPoint blocks mid frame) (extension : OutputExtends t body)
    (width : src.bits = expr.width) (operand : frame.state.integer src arg = .ok word)
    (canonical : word.toNat < 2^src.bits) (grow : kind = .sext → src.bits ≤ dst.bits)
    (emitted : (VeIR.expression base expr).run s = .ok (arg, mid))
    (built : (VeIR.expression base (.cast kind dst.bits expr)).run s = .ok (result, t)) :
    ∃ fuel after, ScopedSteps blocks mod.returnCount (fun name => src.bits ≠ dst.bits ∧ name = result.name)
      frame fuel after ∧ AtPoint blocks t after ∧ after.state.memory = frame.state.memory ∧
      after.state.integer dst result = .ok (mask dst.bits (if kind == .sext then signExtend src.bits word else word)) := by
  rw [VeIR.expression, StateT.run_bind, emitted, ← width] at built
  obtain ⟨fuel, after, steps, atEnd, memory, value⟩ :=
    veir_convert_steps assembly mid t frame src dst (kind == .sext) arg result word point extension built operand canonical
  exact ⟨fuel, after, steps, atEnd, memory, (cast_result kind src dst word grow) ▸ value⟩

/-- Complete the compiled binary operation after its two operands have
    executed. The equal-width nonshift and comparison paths are one step. -/
theorem veir_nonshift_after_operands_steps {blocks : Blocks} {setup body : VeIR.Output} {mod : VeIRModule}
    (assembly : BodyAssembly setup body mod blocks) (s mid last t : VeIR.Output) (frame : VeIRCore.Frame)
    (base : Nat) (op : Binary) (lhs rhs : Expr) (w : Width) (a b ref : Ref) (left right : UInt64)
    (point : AtPoint blocks last frame) (extension : OutputExtends t body)
    (width : w.bits = lhs.width) (nonshift : (VeIR.opcode op).isShift = false)
    (leftLive : frame.state.integer w a = .ok left) (rightLive : frame.state.integer w b = .ok right)
    (emittedLeft : (VeIR.expression base lhs).run s = .ok (a, mid))
    (emittedRight : (VeIR.expression base rhs).run mid = .ok (b, last))
    (built : (VeIR.expression base (.binary op lhs rhs)).run s = .ok (ref, t)) :
    ∃ (after : VeIRCore.Frame) (w' : Width), w'.bits = (Expr.binary op lhs rhs).width ∧
      ScopedSteps blocks mod.returnCount (· = ref.name) frame 1 after ∧ AtPoint blocks t after ∧
      after.state.memory = frame.state.memory ∧ after.state.integer w' ref = .ok (evalBinary op w.bits left right) := by
  have choice : (op == .shl || op == .lshr || op == .ashr) = false := by
    cases op <;> first | rfl | cases nonshift
  rw [VeIR.expression, StateT.run_bind, emittedLeft] at built
  have rhsRun : ((VeIR.expression base rhs >>= fun right =>
      if op == .shl || op == .lshr || op == .ashr then VeIR.emitShift (VeIR.opcode op) lhs.width rhs.width a right
      else if op.comparison then VeIR.cmp (VeIR.predicate op) a right lhs.width
      else VeIR.bin (VeIR.opcode op) a right lhs.width).run mid) = .ok (ref, t) := built
  rw [StateT.run_bind, emittedRight] at rhsRun
  cases compare : op.comparison with
  | false =>
    have bin : (VeIR.bin (VeIR.opcode op) a b w.bits).run last = .ok (ref, t) := by
      simp only [choice, compare, Bool.false_eq_true, ite_false, ← width] at rhsRun
      exact rhsRun
    obtain ⟨after, steps, reached, memory, result⟩ := veir_bin_steps assembly last t frame _ w a b ref left right _
      point extension bin leftLive rightLive (veir_nonshift_binop op w left right compare nonshift)
    exact ⟨after, w, by simp [Expr.width, compare, width], steps, reached, memory, result⟩
  | true =>
    have cmp : (VeIR.cmp (VeIR.predicate op) a b w.bits).run last = .ok (ref, t) := by
      simp only [choice, compare, Bool.false_eq_true, ite_false, ite_true, ← width] at rhsRun
      exact rhsRun
    obtain ⟨after, steps, reached, memory, result⟩ := veir_cmp_steps assembly last t frame _ w a b ref left right
      point extension cmp leftLive rightLive
    exact ⟨after, w1, by simp [Expr.width, compare, w1], steps, reached, memory,
      (veir_icmp_sound op w left right compare) ▸ result⟩

private theorem masked_complement (v m : UInt64) : ((~~~v) &&& m) = ((v &&& m) ^^^ ((~~~0) &&& m)) := by
  apply UInt64.toBitVec_inj.mp
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_not, UInt64.toBitVec_xor, UInt64.toBitVec_zero]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  change (~~~v.toBitVec &&& m.toBitVec)[i] = ((v.toBitVec &&& m.toBitVec) ^^^ (BitVec.allOnes 64 &&& m.toBitVec))[i]
  simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_xor, BitVec.getElem_allOnes, Bool.true_and]
  cases v.toBitVec[i] <;> cases m.toBitVec[i] <;> decide

/-- The emitted XOR against all ones at the operand width gives the source
    bitwise complement once the canonical operand is live. -/
theorem veir_not_after_operand_steps {blocks : Blocks} {setup body : VeIR.Output} {mod : VeIRModule}
    (assembly : BodyAssembly setup body mod blocks) (s mid t : VeIR.Output) (frame : VeIRCore.Frame)
    (base : Nat) (expr : Expr) (w : Width) (arg result : Ref) (word : UInt64)
    (point : AtPoint blocks mid frame) (openBlock : OpenPoint mid) (extension : OutputExtends t body)
    (pool : ConstantsDeclared mid) (constantPrefix : t.constantDecls.toList <+: setup.constantDecls.toList)
    (live : ConstantsLive setup frame.state) (width : w.bits = expr.width)
    (operand : frame.state.integer w arg = .ok word) (canonical : word.toNat < 2^w.bits)
    (emitted : (VeIR.expression base expr).run s = .ok (arg, mid))
    (built : (VeIR.expression base (.unary .not expr)).run s = .ok (result, t)) :
    ∃ after, ScopedSteps blocks mod.returnCount (· = result.name) frame 1 after ∧ AtPoint blocks t after ∧
      after.state.memory = frame.state.memory ∧ after.state.integer w result = .ok (mask w.bits (~~~word)) := by
  rw [VeIR.expression, StateT.run_bind, emitted, ← width] at built
  have lowered : ((VeIR.constant (mask w.bits (~~~0)) w.bits >>= fun ones => VeIR.bin .xor arg ones w.bits).run mid) =
      .ok (result, t) := built
  rw [StateT.run_bind] at lowered
  obtain ⟨⟨ones, withConst⟩, constRun, opRun⟩ := veir_except_bind_ok lowered
  obtain ⟨_, openConst⟩ := veir_constant_mono _ _ mid ones withConst openBlock constRun
  obtain ⟨extendsConst, _⟩ := openBin .xor arg ones w.bits withConst result t openConst opRun
  obtain ⟨atConst, readOnes⟩ := veir_constant_at_point blocks mid withConst setup frame w (mask w.bits (~~~0)) ones
    point pool (extendsConst.constants.trans constantPrefix) live constRun
  have maskOnes := veir_mask_small w (mask w.bits (~~~0)) (veir_mask_bound w.bits (~~~0))
  rw [maskOnes] at readOnes
  have algebra : mask w.bits (~~~word) = word ^^^ mask w.bits (~~~0) := by
    have identity := masked_complement word (2^w.bits - 1).toUInt64
    change mask w.bits (~~~word) = mask w.bits word ^^^ mask w.bits (~~~0) at identity
    simpa only [veir_mask_small w word canonical] using identity
  have evaluated : evalBin .xor w word (mask w.bits (~~~0)) = .ok (mask w.bits (~~~word)) := by
    rw [algebra]
    rfl
  exact veir_bin_steps assembly withConst t frame .xor w arg ones result word _ _ atConst extension opRun
    operand readOnes evaluated

/-- A variable expression agrees with its source slot whether the emitter
    can use an SSA cache hit or needs to execute the guard and load. -/
theorem veir_variable_steps {blocks : Blocks} {setup body : VeIR.Output} {mod : VeIRModule}
    (assembly : BodyAssembly setup body mod blocks) (s t : VeIR.Output) (frame : VeIRCore.Frame)
    (layout : MemoryLayout) (slots first cap base slot : Nat) (w : Width) (ref : Ref)
    (vars : Array (Option UInt64)) (value : Option UInt64) (source : vars[slot]? = some value)
    (point : AtPoint blocks s frame) (openBlock : OpenPoint s) (extension : OutputExtends t body)
    (pool : ConstantsDeclared s) (constantPrefix : t.constantDecls.toList <+: setup.constantDecls.toList)
    (fixed : RuntimeFixed setup layout slots first cap frame.state)
    (names : ∀ name, RuntimeName setup layout slots first name → name.toList[1]? ≠ some 'v')
    (matching : LocalsMatch frame.state base vars) (cache : CacheMatches s frame.state base vars)
    (start : first ≤ base + slot) (bound : base + slot < slots) (localSlot : s.firstLocalSlot ≤ base + slot)
    (built : (VeIR.expression base (.var w.bits slot)).run s = .ok (ref, t))
    (trap : VeIRCore.Block) (trapTarget : blocks["trap"]? = some trap) (trapArgs : trap.args = []) :
    ∃ fuel after, Steps blocks mod.returnCount frame fuel after ∧ after.state.memory = frame.state.memory ∧
      RuntimeFixed setup layout slots first cap after.state ∧
      (match eval vars (.var w.bits slot) with
      | .error _ => after.block = trap ∧ after.index = 0
      | .ok word => AtPoint blocks t after ∧ after.state.integer w ref = .ok word) := by
  cases lookup : s.localValues[base + slot]? with
  | none =>
    exact (veir_uncached_variable_steps assembly s t frame layout slots first cap base slot w ref vars value
      source point openBlock extension pool constantPrefix fixed names matching start bound localSlot lookup built
      trap trapTarget trapArgs)
  | some arg =>
    obtain ⟨fuel, after, word, steps, reached, memory, evaluated, result⟩ :=
      veir_cached_variable_steps assembly s t frame base slot w vars value arg ref point extension source lookup cache built
    have cast : (VeIR.convert arg w64.bits w.bits false).run s = .ok (ref, t) := by
      rw [VeIR.expression, StateT.run_bind, veir_readLocal_cacheHit _ _ _ lookup] at built
      exact built
    have preserve (name : String) (required : RuntimeName setup layout slots first name) :
        ¬ (64 ≠ w.bits ∧ name = ref.name) := by
      rintro ⟨different, rfl⟩
      exact names _ required (convert_writes_v s t w64 w arg ref false cast different)
    refine ⟨fuel, after, steps.steps, memory, fixed.ofScopedSteps memory steps preserve, ?_⟩
    rw [evaluated]
    exact ⟨reached, result⟩

/-- A validated select emits two separately entered arms and an SSA join.
    The live condition ends its block before either arm begins. -/
theorem veir_select_emits_arms (base : Nat) (cond yes no : Expr) (s t : VeIR.Output) (result : Ref)
    (boolean : cond.width = 1) (built : (VeIR.expression base (.select cond yes no)).run s = .ok (result, t)) :
    ∃ (condRef yesRef noRef : Ref) (trueLabel falseLabel join : String)
      (condOut branchIn branchOut yesIn yesOut yesEnd noIn noOut noEnd : VeIR.Output),
      (VeIR.expression base cond).run s = .ok (condRef, condOut) ∧
      (VeIR.condBranch condRef trueLabel falseLabel).run branchIn = .ok ((), branchOut) ∧
      condOut.blocks = branchIn.blocks ∧ condOut.point = branchIn.point ∧
      ∃ w : Width, w.bits = yes.width ∧ result.ty = .int w ∧
      (VeIR.begin trueLabel).run branchOut = .ok ((), yesIn) ∧
      (VeIR.expression base yes).run yesIn = .ok (yesRef, yesOut) ∧
      (VeIR.branch join [yesRef]).run yesOut = .ok ((), yesEnd) ∧
      (VeIR.begin falseLabel).run yesEnd = .ok ((), noIn) ∧
      (VeIR.expression base no).run noIn = .ok (noRef, noOut) ∧
      (VeIR.branch join [noRef]).run noOut = .ok ((), noEnd) ∧
      (VeIR.begin join [result]).run noEnd = .ok ((), t) := by
  rw [VeIR.expression] at built
  simp only [boolean, beq_self_eq_true, ite_true, pure_bind, StateT.run_bind] at built
  obtain ⟨⟨condRef, condOut⟩, condRun, more⟩ := veir_except_bind_ok built
  obtain ⟨⟨trueLabel, s1⟩, nameTrue, more⟩ := veir_except_bind_ok more
  obtain ⟨⟨falseLabel, s2⟩, nameFalse, more⟩ := veir_except_bind_ok more
  obtain ⟨⟨join, s3⟩, nameJoin, more⟩ := veir_except_bind_ok more
  obtain ⟨⟨name, s4⟩, nameResult, more⟩ := veir_except_bind_ok more
  cases typeCheck : Width.checked yes.width with
  | error _ =>
    simp [typeCheck, StateT.run_monadLift, bind, Except.bind] at more
  | ok w =>
    have lifted : ((liftM (Width.checked yes.width) : VeIR.Emit Width).run s4) = .ok (w, s4) := by
      simp [StateT.run_monadLift, typeCheck, bind, Except.bind, pure, Except.pure]
    rw [lifted] at more
    change (_ >>= _) = (Except.ok (result, t) : Except String (Ref × VeIR.Output)) at more
    have dropLift {α β : Type} (a : α) (k : α → Except String β) :
        (Except.ok a >>= k) = k a := rfl
    rw [dropLift] at more
    obtain ⟨⟨⟨⟩, branchOut⟩, branchRun, more⟩ := veir_except_bind_ok more
    obtain ⟨⟨⟨⟩, yesIn⟩, trueRun, more⟩ := veir_except_bind_ok more
    obtain ⟨⟨yesRef, yesOut⟩, yesRun, more⟩ := veir_except_bind_ok more
    obtain ⟨⟨⟨⟩, yesEnd⟩, yesBranch, more⟩ := veir_except_bind_ok more
    obtain ⟨⟨⟨⟩, noIn⟩, falseRun, more⟩ := veir_except_bind_ok more
    obtain ⟨⟨noRef, noOut⟩, noRun, more⟩ := veir_except_bind_ok more
    obtain ⟨⟨⟨⟩, noEnd⟩, noBranch, more⟩ := veir_except_bind_ok more
    obtain ⟨⟨⟨⟩, joinOut⟩, joinRun, more⟩ := veir_except_bind_ok more
    change (Except.ok (VeIR.intRef ("%" ++ name) w, joinOut) : Except String _) = .ok (result, t) at more
    cases more
    have unchanged : condOut.blocks = s4.blocks ∧ condOut.point = s4.point := by
      simp only [veir_fresh, Except.ok.injEq, Prod.mk.injEq] at nameTrue nameFalse nameJoin nameResult
      rw [← nameResult.2, ← nameJoin.2, ← nameFalse.2, ← nameTrue.2]
      exact ⟨rfl, rfl⟩
    have bits : w.bits = yes.width := by
      by_cases pos : 0 < yes.width <;> by_cases bound : yes.width ≤ 64
      · simp [Width.checked, pos, bound] at typeCheck
        exact congrArg Width.bits typeCheck.symm
      all_goals simp [Width.checked, pos, bound] at typeCheck
    exact ⟨condRef, yesRef, noRef, trueLabel, falseLabel, join, condOut, s4, branchOut,
      yesIn, yesOut, yesEnd, noIn, noOut, noEnd, condRun, branchRun, unchanged.1, unchanged.2,
      w, bits, rfl, trueRun, yesRun, yesBranch, falseRun, noRun, noBranch, joinRun⟩

/-- Resolve a fresh builder block in the assembled map. It starts at index
    zero with an empty cache, even if later emission extends its body. -/
theorem veir_begin_in_map {blocks : Blocks} {setup body : VeIR.Output} {mod : VeIRModule}
    (assembly : BodyAssembly setup body mod blocks) (s t : VeIR.Output) (label : String) (args : List Ref)
    (built : (VeIR.begin label args).run s = .ok ((), t)) (extension : OutputExtends t body) :
    ∃ target, blocks[label]? = some target ∧ target.args = args ∧ t.localValues = {} ∧
      ∀ state, AtPoint blocks t ⟨target, 0, state⟩ := by
  cases Except.ok.inj built
  have draft := Array.getElem?_push_size (xs := s.blocks) (x := (⟨label, args, #[], none⟩ : VeIR.DraftBlock))
  obtain ⟨target, mapped, arity, _, _⟩ := veir_finish_body_prefix _ setup body mod mod.returnCount s.blocks.size
    ⟨label, args, #[], none⟩ blocks assembly.header extension draft assembly.assembly assembly.blockMap
  exact ⟨target, mapped, arity, rfl, fun _ => ⟨_, draft, mapped, rfl⟩⟩

private theorem lookup_of_integer {s : VeIRCore.State} {w : Width} {r : Ref} {v : UInt64}
    (h : s.integer w r = .ok v) : s.lookup r = .ok (.int w v) := by
  unfold VeIRCore.State.integer at h
  obtain ⟨value, read, result⟩ := veir_except_bind_ok h
  cases value with
  | ptr _ => cases result
  | int width word =>
    by_cases same : width = w
    · subst width
      have eq : word = v := Except.ok.inj (by simpa [bind, Except.bind, pure, Except.pure] using result : (Except.ok word : Except String UInt64) = Except.ok v)
      cases eq
      exact read
    · simp [same, bind, Except.bind, pure, Except.pure] at result

/-- Execute the branch ending a select arm and bind its result at the join. -/
theorem veir_branch_value_steps {blocks : Blocks} {setup body : VeIR.Output} {mod : VeIRModule}
    (assembly : BodyAssembly setup body mod blocks) (s t : VeIR.Output) (frame : VeIRCore.Frame)
    (label : String) (join : VeIRCore.Block) (w : Width) (arg result : Ref) (word : UInt64)
    (point : AtPoint blocks s frame) (extension : OutputExtends t body)
    (built : (VeIR.branch label [arg]).run s = .ok ((), t))
    (target : blocks[label]? = some join) (args : join.args = [result])
    (operand : frame.state.integer w arg = .ok word) (typed : result.ty = .int w) :
    ∃ after, ScopedSteps blocks mod.returnCount (· = result.name) frame 1 after ∧ after.block = join ∧
      after.index = 0 ∧ after.state.memory = frame.state.memory ∧ after.state.integer w result = .ok word := by
  obtain ⟨before, found, inMap, index⟩ := point
  cases Except.ok.inj built
  let closed : VeIR.DraftBlock := {before with term := some (.br ⟨label, [arg]⟩)}
  have after : (s.blocks.modify s.point fun b => {b with term := closed.term})[s.point]? = some closed := by
    simp [closed, Array.getElem?_modify, found]
  obtain ⟨lowered, resolved, _, _, blockEq⟩ := veir_finish_body_prefix _ setup body mod mod.returnCount s.point
    closed blocks assembly.header extension after assembly.assembly assembly.blockMap
  have same := Option.some.inj (inMap.symm.trans resolved)
  have compiled : frame.block = ⟨before.label, before.args, before.body, .br ⟨label, [arg]⟩⟩ :=
    same.trans (blockEq _ rfl)
  apply veir_single_argument_join_steps blocks mod.returnCount frame label join w arg result word
    _ _ target args (lookup_of_integer operand) typed
  · rw [compiled, index]; simp
  · rw [compiled]

/-- When the condition has been evaluated, the compiled select executes just
    the selected arm and joins with exactly that arm's result. The arm
    hypothesis is the recursive expression simulation at a fresh block. -/
theorem veir_select_after_condition_steps {blocks : Blocks} {setup body : VeIR.Output} {mod : VeIRModule}
    (assembly : BodyAssembly setup body mod blocks) (base : Nat) (cond yes no : Expr)
    (s t : VeIR.Output) (result : Ref) (frame : VeIRCore.Frame) (vars : Array (Option UInt64))
    (boolean : cond.width = 1) (widths : no.width = yes.width) (extension : OutputExtends t body)
    (openBlock : OpenPoint s) (built : (VeIR.expression base (.select cond yes no)).run s = .ok (result, t))
    (bit : UInt64) (tested : eval vars cond = .ok bit)
    (condition : ∀ ref out, (VeIR.expression base cond).run s = .ok (ref, out) →
      AtPoint blocks out frame ∧ frame.state.integer w1 ref = .ok bit)
    (trap : VeIRCore.Block)
    (executeArm : ∀ (arm : Expr), (arm = yes ∨ arm = no) →
      ∀ (armIn armOut : VeIR.Output) (arg : Ref) (entry : VeIRCore.Frame),
        (VeIR.expression base arm).run armIn = .ok (arg, armOut) → OutputExtends armOut body →
        AtPoint blocks armIn entry → armIn.localValues = {} → entry.state = frame.state →
        ∃ fuel after, Steps blocks mod.returnCount entry fuel after ∧ after.state.memory = entry.state.memory ∧
          match eval vars arm with
          | .error _ => after.block = trap ∧ after.index = 0
          | .ok word => AtPoint blocks armOut after ∧ ∀ w : Width, w.bits = arm.width →
              after.state.integer w arg = .ok word) :
    ∃ fuel after, Steps blocks mod.returnCount frame fuel after ∧ after.state.memory = frame.state.memory ∧
      match eval vars (.select cond yes no) with
      | .error _ => after.block = trap ∧ after.index = 0
      | .ok word => AtPoint blocks t after ∧ t.localValues = {} ∧
          ∃ w : Width, w.bits = yes.width ∧ after.state.integer w result = .ok word := by
  obtain ⟨condRef, yesRef, noRef, yesLabel, noLabel, joinLabel, condOut, branchIn, branchOut,
    yesIn, yesOut, yesEnd, noIn, noOut, noEnd, condRun, condBranch, sameBlocks, samePoint,
    w, bits, typed, beginYes, runYes, endYes, beginNo, runNo, endNo, beginJoin⟩ :=
    veir_select_emits_arms base cond yes no s t result boolean built
  obtain ⟨atCond, condVal⟩ := condition condRef condOut condRun
  have atBranch : AtPoint blocks branchIn frame := by
    unfold AtPoint at *
    rwa [← sameBlocks, ← samePoint]
  have branchOpen : OpenPoint branchIn := by
    have h := (veir_expression_mono base cond) _ _ _ openBlock condRun |>.2
    unfold OpenPoint at *
    rwa [← sameBlocks, ← samePoint]
  obtain ⟨beginYesExt, yesOpen⟩ := veir_begin_mono yesLabel [] _ _ _ trivial beginYes
  obtain ⟨runYesExt, yesOutOpen⟩ := veir_expression_mono base yes _ _ _ yesOpen runYes
  obtain ⟨endYesExt, _⟩ := veir_terminate_mono (.br ⟨joinLabel, [yesRef]⟩) _ _ _ yesOutOpen endYes
  obtain ⟨beginNoExt, noOpen⟩ := veir_begin_mono noLabel [] _ _ _ trivial beginNo
  obtain ⟨runNoExt, noOutOpen⟩ := veir_expression_mono base no _ _ _ noOpen runNo
  obtain ⟨endNoExt, _⟩ := veir_terminate_mono (.br ⟨joinLabel, [noRef]⟩) _ _ _ noOutOpen endNo
  obtain ⟨joinExt, _⟩ := veir_begin_mono joinLabel [result] _ _ _ trivial beginJoin
  have noEndExt := joinExt.trans extension
  have noOutExt := endNoExt.trans noEndExt
  have noInExt := runNoExt.trans noOutExt
  have yesEndExt := beginNoExt.trans noInExt
  have yesOutExt := endYesExt.trans yesEndExt
  have yesInExt := runYesExt.trans yesOutExt
  have branchExt := beginYesExt.trans yesInExt
  obtain ⟨join, joinMapped, joinArgs, joinCache, joinPoint⟩ :=
    veir_begin_in_map assembly noEnd t joinLabel [result] beginJoin extension
  have selected (arm : Expr) (isArm : arm = yes ∨ arm = no) (armBits : w.bits = arm.width)
      (armStart armIn armOut armEnd : VeIR.Output) (arg : Ref)
      (label : String) (chosen : (if bit != 0 then yesLabel else noLabel) = label)
      (openArm : (VeIR.begin label).run armStart = .ok ((), armIn))
      (runArm : (VeIR.expression base arm).run armIn = .ok (arg, armOut))
      (closeArm : (VeIR.branch joinLabel [arg]).run armOut = .ok ((), armEnd))
      (inExt : OutputExtends armIn body) (outExt : OutputExtends armOut body) (endExt : OutputExtends armEnd body) :
      ∃ fuel after, Steps blocks mod.returnCount frame fuel after ∧ after.state.memory = frame.state.memory ∧
        match eval vars arm with
        | .error _ => after.block = trap ∧ after.index = 0
        | .ok word => AtPoint blocks t after ∧ t.localValues = {} ∧
            ∃ w : Width, w.bits = yes.width ∧ after.state.integer w result = .ok word := by
    obtain ⟨entry, mapped, empty, cache, point⟩ := veir_begin_in_map assembly armStart armIn label [] openArm inExt
    have entered := veir_condBranch_steps assembly branchIn branchOut frame atBranch branchExt condRef yesLabel
      noLabel bit entry condBranch condVal (chosen ▸ mapped) empty
    obtain ⟨fuel, after, ran, memory, outcome⟩ := executeArm arm isArm armIn armOut arg ⟨entry, 0, frame.state⟩
      runArm outExt (point _) cache rfl
    cases read : eval vars arm with
    | error _ =>
      rw [read] at outcome
      exact ⟨_, after, entered.steps.trans ran, memory, outcome⟩
    | ok word =>
      rw [read] at outcome
      obtain ⟨joined, stepped, blockEq, indexEq, unchanged, value⟩ :=
        veir_branch_value_steps assembly armOut armEnd after joinLabel join w arg result word
          outcome.1 endExt closeArm joinMapped joinArgs (outcome.2 w armBits) typed
      have point : AtPoint blocks t joined := by
        cases joined
        cases blockEq
        cases indexEq
        exact joinPoint _
      exact ⟨_, joined, (entered.steps.trans ran).trans stepped.steps, unchanged.trans memory,
        point, joinCache, w, bits, value⟩
  rw [eval, tested]
  by_cases zero : bit = 0
  · have chosen : (if bit != 0 then yesLabel else noLabel) = noLabel := by simp [zero]
    have source : (do let b ← (Except.ok bit : Except String UInt64); if b != 0 then eval vars yes else eval vars no) =
        eval vars no := by simp [zero, bind, Except.bind]
    rw [source]
    exact selected no (Or.inr rfl) (bits.trans widths.symm) yesEnd noIn noOut noEnd noRef noLabel chosen
      beginNo runNo endNo noInExt noOutExt noEndExt
  · have chosen : (if bit != 0 then yesLabel else noLabel) = yesLabel := by simp [zero]
    have source : (do let b ← (Except.ok bit : Except String UInt64); if b != 0 then eval vars yes else eval vars no) =
        eval vars yes := by simp [zero, bind, Except.bind]
    rw [source]
    exact selected yes (Or.inl rfl) bits branchOut yesIn yesOut yesEnd yesRef yesLabel chosen
      beginYes runYes endYes yesInExt yesOutExt yesEndExt

/-- A live input whose name cannot be assigned by a later `inst`. -/
private def BeforeInst (name : String) (stamp : Nat) : Prop :=
  ∀ n, stamp ≤ n → name ≠ s!"%v{n}"

private def NewInst (lo hi : Nat) (name : String) : Prop :=
  ∃ n, lo ≤ n ∧ n < hi ∧ name = s!"%v{n}"

private theorem BeforeInst.mono {name : String} {lo hi : Nat} (old : BeforeInst name lo) (le : lo ≤ hi) :
    BeforeInst name hi := fun n hn => old n (Nat.le_trans le hn)

private theorem BeforeInst.fresh (n : Nat) : BeforeInst s!"%v{n}" (n + 1) := by
  intro m later equal
  change String.append "%v" (Nat.repr n) = String.append "%v" (Nat.repr m) at equal
  have := Nat.repr_injective ((String.append_right_inj "%v").mp equal)
  omega

private theorem BeforeInst.exclude {name : String} {lo hi : Nat} (old : BeforeInst name lo) : ¬NewInst lo hi name := by
  rintro ⟨n, start, _, named⟩
  exact old n start named

private theorem BeforeInst.other {name : String} (other : name.toList[1]? ≠ some 'v') (lo : Nat) : BeforeInst name lo := by
  intro n _ eq
  apply other
  rw [eq]
  change ("%v" ++ (Nat.repr n)).toList[1]? = some 'v'
  rw [String.toList_append]
  rfl

private structure InlineView (blocks : Blocks) (setup : VeIR.Output) (s : VeIR.Output) (f : VeIRCore.Frame) : Prop where
  point : AtPoint blocks s f
  pool : ConstantsDeclared s
  constants : ConstantsLive setup f.state

private structure InlineExec (blocks : Blocks) (returns : Nat) (setup : VeIR.Output) (s t : VeIR.Output)
    (f g : VeIRCore.Frame) (fuel : Nat) : Prop where
  steps : ScopedSteps blocks returns (NewInst s.nextName t.nextName) f fuel g
  order : s.nextName ≤ t.nextName
  memory : g.state.memory = f.state.memory
  view : InlineView blocks setup t g

private theorem InlineExec.read {blocks : Blocks} {returns fuel : Nat} {setup s t : VeIR.Output}
    {f g : VeIRCore.Frame} (h : InlineExec blocks returns setup s t f g fuel)
    {ref : Ref} {w : Width} {v : UInt64} (live : f.state.integer w ref = .ok v)
    (past : BeforeInst ref.name s.nextName) : g.state.integer w ref = .ok v :=
  (veir_integer_congr _ _ (h.steps.frame ref.name past.exclude)).trans live

private theorem InlineExec.trans {blocks : Blocks} {returns m n : Nat} {setup s t u : VeIR.Output}
    {f g h : VeIRCore.Frame} (a : InlineExec blocks returns setup s t f g m)
    (b : InlineExec blocks returns setup t u g h n) : InlineExec blocks returns setup s u f h (m + n) := by
  have left := a.steps.monoWrites (writes' := NewInst s.nextName u.nextName) fun _ ⟨i, lo, hi, eq⟩ =>
    ⟨i, lo, Nat.lt_of_lt_of_le hi b.order, eq⟩
  have right := b.steps.monoWrites (writes' := NewInst s.nextName u.nextName) fun _ ⟨i, lo, hi, eq⟩ =>
    ⟨i, Nat.le_trans a.order lo, hi, eq⟩
  exact ⟨left.trans right, Nat.le_trans a.order b.order, b.memory.trans a.memory, b.view⟩

private theorem executeInst {blocks : Blocks} {setup body : VeIR.Output} {mod : VeIRModule}
    (assembly : BodyAssembly setup body mod blocks)
    {s t : VeIR.Output} {frame : VeIRCore.Frame} {op : Op} {ref : Ref} {w : Width} {value : UInt64}
    (view : InlineView blocks setup s frame) (extension : OutputExtends t body)
    (fixedNames : ∀ name w v, Instruction.bind name (.const w v) ∈ setup.constantDecls.toList →
      name.toList[1]? ≠ some 'v')
    (emit : (VeIR.inst op).run s = .ok (ref, t)) (typed : op.resultType = .int w)
    (eval : evalOp frame.state op = .ok (.int w value, frame.state)) :
    ∃ after, InlineExec blocks mod.returnCount setup s t frame after 1 ∧
      after.state.integer w ref = .ok value ∧ BeforeInst ref.name t.nextName := by
  obtain ⟨after, steps, atEnd, memory, result, kind⟩ :=
    veir_inst_steps assembly s t frame op ref (.int w value) view.point extension emit eval
  have facts : ref.name = s!"%v{s.nextName}" ∧ t.nextName = s.nextName + 1 ∧
      t.constants = s.constants ∧ t.constantDecls = s.constantDecls := by
    rw [veir_inst] at emit
    cases Except.ok.inj emit
    exact ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨after, ⟨steps.monoWrites ?_, by omega, memory, atEnd, ?_, ?_⟩,
    veir_integer_of_value (kind.trans typed) result, ?_⟩
  · intro name equal
    exact ⟨s.nextName, Nat.le_refl _, by omega, equal.trans facts.1⟩
  · unfold ConstantsDeclared
    rw [facts.2.2.1, facts.2.2.2]
    exact view.pool
  · intro name width word decl
    have kept := steps.frame name (by
      intro equal
      exact BeforeInst.other (fixedNames _ _ _ decl) _ _ (Nat.le_refl _) (equal.trans facts.1))
    exact (veir_integer_congr _ _ kept).trans (view.constants name width word decl)
  · rw [facts.1, facts.2.1]
    exact BeforeInst.fresh _

private theorem executeConvert {blocks : Blocks} {setup body : VeIR.Output} {mod : VeIRModule}
    (assembly : BodyAssembly setup body mod blocks)
    {s t : VeIR.Output} {frame : VeIRCore.Frame} {src dst : Width} {arg ref : Ref} {word : UInt64}
    (view : InlineView blocks setup s frame) (extension : OutputExtends t body)
    (fixedNames : ∀ name w v, Instruction.bind name (.const w v) ∈ setup.constantDecls.toList →
      name.toList[1]? ≠ some 'v')
    (emit : (VeIR.convert arg src.bits dst.bits false).run s = .ok (ref, t))
    (value : frame.state.integer src arg = .ok word) (canonical : word.toNat < 2^src.bits)
    (past : BeforeInst arg.name s.nextName) :
    ∃ fuel after, InlineExec blocks mod.returnCount setup s t frame after fuel ∧
      after.state.integer dst ref = .ok (mask dst.bits word) ∧ BeforeInst ref.name t.nextName := by
  by_cases eq : src.bits = dst.bits
  · have same : src = dst := by cases src; cases dst; congr
    subst dst
    simp only [VeIR.convert, beq_self_eq_true, ite_true, StateT.run_pure] at emit
    cases Except.ok.inj emit
    exact ⟨0, frame, ⟨.refl _, Nat.le_refl _, rfl, view⟩, by simpa only [veir_mask_small _ _ canonical] using value, past⟩
  · have added : (VeIR.inst (conversionOp src dst false arg)).run s = .ok (ref, t) := by
      unfold VeIR.convert at emit
      simp only [beq_iff_eq, eq, ite_false, checked_width] at emit
      exact emit
    have typed : (conversionOp src dst false arg).resultType = .int dst := by
      unfold conversionOp
      split <;> rfl
    obtain ⟨after, steps, held, live⟩ := executeInst assembly view extension fixedNames added typed
      (conversion_evaluates frame.state src dst false arg word value canonical eq)
    exact ⟨1, after, steps, held, live⟩

private theorem executeConstant {blocks : Blocks} {setup body : VeIR.Output} {returns : Nat}
    {s t : VeIR.Output} {frame : VeIRCore.Frame} {w : Width} {ref : Ref} {word : UInt64}
    (view : InlineView blocks setup s frame) (opens : OpenPoint s)
    (constantPrefix : body.constantDecls.toList <+: setup.constantDecls.toList)
    (extension : OutputExtends t body)
    (fixedNames : ∀ name w v, Instruction.bind name (.const w v) ∈ setup.constantDecls.toList →
      name.toList[1]? ≠ some 'v')
    (emit : (VeIR.constant word w.bits).run s = .ok (ref, t)) :
    InlineExec blocks returns setup s t frame frame 0 ∧ frame.state.integer w ref = .ok (mask w.bits word) ∧
      BeforeInst ref.name t.nextName := by
  have mono := (veir_constant_mono word w.bits) _ _ _ opens emit |>.1
  have included := extension.constants.trans constantPrefix
  obtain ⟨point, value⟩ := veir_constant_at_point blocks s t setup frame w word ref view.point view.pool
    included view.constants emit
  obtain ⟨pool, hit⟩ := veir_constant_declared _ _ _ _ _ view.pool emit
  obtain ⟨_, _, _, decl⟩ := pool _ _ _ hit
  exact ⟨⟨.refl _, mono.nextName, rfl, point, pool, view.constants⟩, value,
    BeforeInst.other (fixedNames _ _ _ (included.subset decl)) _⟩

private theorem executeCompare {blocks : Blocks} {setup body : VeIR.Output} {mod : VeIRModule}
    (assembly : BodyAssembly setup body mod blocks)
    {s t : VeIR.Output} {frame : VeIRCore.Frame} {pred : Pred} {w : Width} {a b ref : Ref} {left right : UInt64}
    (view : InlineView blocks setup s frame) (extension : OutputExtends t body)
    (fixedNames : ∀ name w v, Instruction.bind name (.const w v) ∈ setup.constantDecls.toList →
      name.toList[1]? ≠ some 'v')
    (emit : (VeIR.cmp pred a b w.bits).run s = .ok (ref, t))
    (lhs : frame.state.integer w a = .ok left) (rhs : frame.state.integer w b = .ok right) :
    ∃ after, InlineExec blocks mod.returnCount setup s t frame after 1 ∧
      after.state.integer w1 ref = .ok (truth (evalPred pred w left right)) ∧ BeforeInst ref.name t.nextName := by
  have added : (VeIR.inst (.icmp pred w a b)).run s = .ok (ref, t) := by
    unfold VeIR.cmp at emit
    rw [checked_width] at emit
    exact emit
  exact executeInst assembly view extension fixedNames added rfl
    (by simp [evalOp, lhs, rhs, bind, Except.bind, pure, Except.pure])

private theorem executeSelect {blocks : Blocks} {setup body : VeIR.Output} {mod : VeIRModule}
    (assembly : BodyAssembly setup body mod blocks)
    {s t : VeIR.Output} {frame : VeIRCore.Frame} {w : Width} {cond a b ref : Ref} {bit left right : UInt64}
    (view : InlineView blocks setup s frame) (extension : OutputExtends t body)
    (fixedNames : ∀ name w v, Instruction.bind name (.const w v) ∈ setup.constantDecls.toList →
      name.toList[1]? ≠ some 'v')
    (emit : (VeIR.select cond a b w.bits).run s = .ok (ref, t))
    (test : frame.state.integer w1 cond = .ok bit)
    (lhs : frame.state.integer w a = .ok left) (rhs : frame.state.integer w b = .ok right) :
    ∃ after, InlineExec blocks mod.returnCount setup s t frame after 1 ∧
      after.state.integer w ref = .ok (if bit != 0 then left else right) ∧ BeforeInst ref.name t.nextName := by
  have added : (VeIR.inst (.select cond a b w)).run s = .ok (ref, t) := by
    unfold VeIR.select at emit
    rw [checked_width] at emit
    exact emit
  exact executeInst assembly view extension fixedNames added rfl
    (by simp [evalOp, test, lhs, rhs, bind, Except.bind, pure, Except.pure])

private theorem executeBin {blocks : Blocks} {setup body : VeIR.Output} {mod : VeIRModule}
    (assembly : BodyAssembly setup body mod blocks)
    {s t : VeIR.Output} {frame : VeIRCore.Frame} {op : BinOp} {w : Width} {a b ref : Ref} {left right result : UInt64}
    (view : InlineView blocks setup s frame) (extension : OutputExtends t body)
    (fixedNames : ∀ name w v, Instruction.bind name (.const w v) ∈ setup.constantDecls.toList →
      name.toList[1]? ≠ some 'v')
    (emit : (VeIR.bin op a b w.bits).run s = .ok (ref, t))
    (lhs : frame.state.integer w a = .ok left) (rhs : frame.state.integer w b = .ok right)
    (defined : evalBin op w left right = .ok result) :
    ∃ after, InlineExec blocks mod.returnCount setup s t frame after 1 ∧
      after.state.integer w ref = .ok result ∧ BeforeInst ref.name t.nextName := by
  have added : (VeIR.inst (.binop op w a b)).run s = .ok (ref, t) := by
    unfold VeIR.bin at emit
    rw [checked_width] at emit
    exact emit
  exact executeInst assembly view extension fixedNames added rfl
    (by simp [evalOp, lhs, rhs, defined, bind, Except.bind, pure, Except.pure])

private theorem truth_select (test : Bool) (yes no : UInt64) :
    (if truth test != 0 then yes else no) = (if test then yes else no) := by
  cases test <;> rfl

private theorem overshiftSteps {blocks : Blocks} {setup body : VeIR.Output} {mod : VeIRModule}
    (assembly : BodyAssembly setup body mod blocks) (s t : VeIR.Output) (frame : VeIRCore.Frame)
    (op : BinOp) (w : Width) (a zero out : Ref) (left : UInt64)
    (view : InlineView blocks setup s frame) (opened : OpenPoint s)
    (extension : OutputExtends t body) (constantPrefix : body.constantDecls.toList <+: setup.constantDecls.toList)
    (fixedNames : ∀ name w v, Instruction.bind name (.const w v) ∈ setup.constantDecls.toList →
      name.toList[1]? ≠ some 'v')
    (lhs : frame.state.integer w a = .ok left) (zeroValue : frame.state.integer w zero = .ok 0)
    (pastZero : BeforeInst zero.name s.nextName)
    (emit : ((if op = .ashr then do
        let negative ← VeIR.cmp .slt a zero w.bits
        VeIR.select negative (← VeIR.constant (mask w.bits (~~~0)) w.bits) zero w.bits
      else pure zero : VeIR.Emit Ref).run s) = .ok (out, t)) :
    ∃ fuel after, InlineExec blocks mod.returnCount setup s t frame after fuel ∧
      after.state.integer w out = .ok (if op = .ashr ∧ evalPred .slt w left 0 = true then mask w.bits (~~~0) else 0) ∧
      BeforeInst out.name t.nextName := by
  by_cases arithmetic : op = .ashr
  · simp only [arithmetic, ite_true, StateT.run_bind] at emit
    obtain ⟨⟨negative, checked⟩, compareRun, more⟩ := veir_except_bind_ok emit
    obtain ⟨⟨ones, hasOnes⟩, onesRun, selectRun⟩ := veir_except_bind_ok more
    obtain ⟨_, checkOpen⟩ := openCmp .slt a zero w.bits _ _ _ opened compareRun
    obtain ⟨hoist, onesOpen⟩ := veir_constant_mono _ w.bits _ _ _ checkOpen onesRun
    obtain ⟨sel, _⟩ := openSelect negative ones zero w.bits _ _ _ onesOpen selectRun
    have afterConst := sel.trans extension
    obtain ⟨afterCmp, cmp, sign, signOld⟩ := executeCompare assembly view (hoist.trans afterConst)
      fixedNames compareRun lhs zeroValue
    obtain ⟨constant, readOnes, _⟩ := executeConstant (returns := mod.returnCount) (w := w)
      cmp.view checkOpen constantPrefix afterConst fixedNames onesRun
    have oldZero := constant.read (cmp.read zeroValue pastZero) (pastZero.mono cmp.order)
    obtain ⟨after, select, value, old⟩ := executeSelect assembly constant.view extension fixedNames selectRun
      (constant.read sign signOld) readOnes oldZero
    rw [veir_mask_small w _ (veir_mask_bound w.bits (~~~0)), truth_select] at value
    refine ⟨_, after, (cmp.trans constant).trans select, ?_, old⟩
    simpa only [arithmetic, true_and] using value
  · simp only [arithmetic, ite_false, StateT.run_pure] at emit
    cases Except.ok.inj emit
    exact ⟨0, frame, ⟨.refl _, Nat.le_refl _, rfl, view⟩, by simpa only [arithmetic, false_and, ite_false] using zeroValue,
      pastZero⟩

/-- Execute the emitted guarded shift in the assembled CFG. The wide guard
    selects a safe count before truncation. The LLVM shift is therefore
    defined, and the last select implements the source overshift rule. -/
theorem veir_guarded_shift_steps {blocks : Blocks} {setup body : VeIR.Output} {mod : VeIRModule}
    (assembly : BodyAssembly setup body mod blocks) (s t : VeIR.Output) (frame : VeIRCore.Frame)
    (op : Binary) (w rw : Width) (a right result : Ref) (left count : UInt64)
    (point : AtPoint blocks s frame) (opened : OpenPoint s) (extension : OutputExtends t body)
    (pool : ConstantsDeclared s) (constants : ConstantsLive setup frame.state)
    (constantPrefix : body.constantDecls.toList <+: setup.constantDecls.toList)
    (fixedNames : ∀ name w v, Instruction.bind name (.const w v) ∈ setup.constantDecls.toList →
      name.toList[1]? ≠ some 'v')
    (built : (VeIR.emitShift (VeIR.opcode op) w.bits rw.bits a right).run s = .ok (result, t))
    (shiftOp : op = .shl ∨ op = .lshr ∨ op = .ashr) (slow : VeIR.shortShift rw.bits w.bits = false)
    (lhs : frame.state.integer w a = .ok left) (rhs : frame.state.integer rw right = .ok count)
    (lhsCanonical : left.toNat < 2^w.bits) (rhsCanonical : count.toNat < 2^rw.bits)
    (lhsLive : ∀ n, s.nextName ≤ n → a.name ≠ s!"%v{n}")
    (rhsLive : ∀ n, s.nextName ≤ n → right.name ≠ s!"%v{n}") :
    ∃ fuel after, ScopedSteps blocks mod.returnCount
      (fun name => ∃ n, s.nextName ≤ n ∧ n < t.nextName ∧ name = s!"%v{n}") frame fuel after ∧
      AtPoint blocks t after ∧ after.state.memory = frame.state.memory ∧
      after.state.integer w result = .ok (shift op w.bits left count) := by
  unfold VeIR.emitShift at built
  simp only [slow, Bool.false_eq_true, ite_false, StateT.run_bind] at built
  obtain ⟨⟨wide, widened⟩, widenRun, more⟩ := veir_except_bind_ok built
  obtain ⟨⟨widthRef, withWidth⟩, widthRun, more⟩ := veir_except_bind_ok more
  obtain ⟨⟨guard, compared⟩, guardRun, more⟩ := veir_except_bind_ok more
  obtain ⟨⟨wideZero, withWideZero⟩, wideZeroRun, more⟩ := veir_except_bind_ok more
  obtain ⟨⟨safe, masked⟩, guardSelect, more⟩ := veir_except_bind_ok more
  obtain ⟨⟨narrow, narrowed⟩, narrowRun, more⟩ := veir_except_bind_ok more
  obtain ⟨⟨raw, shifted⟩, shiftRun, more⟩ := veir_except_bind_ok more
  obtain ⟨⟨zero, withZero⟩, zeroRun, more⟩ := veir_except_bind_ok more
  let ob : BinOp := VeIR.opcode op
  let fallbackAction : VeIR.Emit Ref := if ob = .ashr then do
    let negative ← VeIR.cmp .slt a zero w.bits
    VeIR.select negative (← VeIR.constant (mask w.bits (~~~0)) w.bits) zero w.bits
    else pure zero
  have tail : ((fallbackAction >>= fun fallback => VeIR.select guard raw fallback w.bits).run withZero) = .ok (result, t) := by
    change ((if ob = .ashr then do
      let negative ← VeIR.cmp .slt a zero w.bits
      let overshift ← VeIR.select negative (← VeIR.constant (mask w.bits (~~~0)) w.bits) zero w.bits
      VeIR.select guard raw overshift w.bits
      else do
      let overshift ← pure zero
      VeIR.select guard raw overshift w.bits : VeIR.Emit Ref).run withZero) = .ok (result, t) at more
    by_cases arithmetic : ob = .ashr
    · simpa only [fallbackAction, arithmetic, ite_true, bind_assoc] using more
    · simpa only [fallbackAction, arithmetic, ite_false] using more
  rw [StateT.run_bind] at tail
  obtain ⟨⟨fallback, withFallback⟩, fallbackRun, resultRun⟩ := veir_except_bind_ok tail
  change (VeIR.select guard raw fallback w.bits).run withFallback = .ok (result, t) at resultRun
  have sameFallback : ((if ob = .ashr then do
      let negative ← VeIR.cmp .slt a zero w.bits
      VeIR.select negative (← VeIR.constant (mask w.bits (~~~0)) w.bits) zero w.bits
      else pure zero : VeIR.Emit Ref).run withZero) = .ok (fallback, withFallback) := fallbackRun
  have fallbackMono : OpenEmit (if ob = .ashr then do
      let negative ← VeIR.cmp .slt a zero w.bits
      VeIR.select negative (← VeIR.constant (mask w.bits (~~~0)) w.bits) zero w.bits
      else pure zero) := by
    split
    · exact openThen (openCmp _ _ _ _) fun _ => openThen (veir_constant_mono _ _) fun _ => openSelect _ _ _ _
    · exact openPure _
  obtain ⟨_, openWide⟩ := openConvert right rw.bits 64 false _ _ _ opened widenRun
  obtain ⟨widthExt, openWidth⟩ := veir_constant_mono w.bits.toUInt64 64 _ _ _ openWide widthRun
  obtain ⟨guardExt, openGuard⟩ := openCmp .ult wide widthRef 64 _ _ _ openWidth guardRun
  obtain ⟨wideZeroExt, openWideZero⟩ := veir_constant_mono 0 64 _ _ _ openGuard wideZeroRun
  obtain ⟨selectExt, openMasked⟩ := openSelect guard wide wideZero 64 _ _ _ openWideZero guardSelect
  obtain ⟨narrowExt, openNarrow⟩ := openConvert safe 64 w.bits false _ _ _ openMasked narrowRun
  obtain ⟨shiftExt, openShifted⟩ := openBin ob a narrow w.bits _ _ _ openNarrow shiftRun
  obtain ⟨zeroExt, openZero⟩ := veir_constant_mono 0 w.bits _ _ _ openShifted zeroRun
  obtain ⟨fallbackExt, openFallback⟩ := fallbackMono _ _ _ openZero sameFallback
  obtain ⟨resultExt, _⟩ := openSelect guard raw fallback w.bits _ _ _ openFallback resultRun
  have finalExt := resultExt.trans extension
  have beforeFallback := fallbackExt.trans finalExt
  have beforeZero := zeroExt.trans beforeFallback
  have beforeShift := shiftExt.trans beforeZero
  have beforeNarrow := narrowExt.trans beforeShift
  have beforeSelect := selectExt.trans beforeNarrow
  have beforeWideZero := wideZeroExt.trans beforeSelect
  have beforeGuard := guardExt.trans beforeWideZero
  have beforeWidth := widthExt.trans beforeGuard
  obtain ⟨_, atWide, wideStep, wideVal, wideOld⟩ := executeConvert assembly (dst := w64)
    ⟨point, pool, constants⟩ beforeWidth fixedNames widenRun rhs rhsCanonical rhsLive
  rw [veir_mask_small w64 count (UInt64.toNat_lt count)] at wideVal
  obtain ⟨widthStep, widthVal, _⟩ := executeConstant (returns := mod.returnCount) (w := w64)
    wideStep.view openWide constantPrefix beforeGuard fixedNames widthRun
  rw [veir_mask_small w64 _ (UInt64.toNat_lt _)] at widthVal
  obtain ⟨atGuard, guardStep, guardVal, guardOld⟩ := executeCompare assembly (w := w64)
    widthStep.view beforeWideZero fixedNames guardRun (widthStep.read wideVal wideOld) widthVal
  let inRange := evalPred .ult w64 count w.bits.toUInt64
  let safeCount := if inRange then count else 0
  have countSteps := widthStep.trans guardStep
  have guarded := wideStep.trans countSteps
  obtain ⟨wideZeroStep, wideZeroVal, _⟩ := executeConstant (returns := mod.returnCount) (w := w64)
    guardStep.view openGuard constantPrefix beforeSelect fixedNames wideZeroRun
  have cLive := (countSteps.trans wideZeroStep).read wideVal wideOld
  obtain ⟨atSafe, selectStep, safeVal, safeOld⟩ := executeSelect assembly (w := w64)
    wideZeroStep.view beforeNarrow fixedNames guardSelect (wideZeroStep.read guardVal guardOld) cLive wideZeroVal
  rw [truth_select] at safeVal
  obtain ⟨_, atNarrow, narrowStep, narrowVal, _⟩ := executeConvert assembly (src := w64) (dst := w)
    selectStep.view beforeShift fixedNames narrowRun safeVal (UInt64.toNat_lt _) safeOld
  have throughCount := guarded.trans ((wideZeroStep.trans selectStep).trans narrowStep)
  obtain ⟨_, defined⟩ := veir_shift_guarded_safe ob w left count
  obtain ⟨rawWord, evaluated⟩ := defined
  have valid : evalBin ob w left (mask w.bits safeCount) = .ok rawWord := by
    rw [(veir_shift_guarded_safe ob w left count).1]
    exact evaluated
  obtain ⟨atShift, shiftStep, shiftedValue, rawOld⟩ := executeBin assembly (w := w)
    narrowStep.view beforeZero fixedNames shiftRun (throughCount.read lhs lhsLive) narrowVal valid
  have throughShift := throughCount.trans shiftStep
  obtain ⟨zeroStep, zeroVal, zeroOld⟩ := executeConstant (returns := mod.returnCount) (w := w)
    shiftStep.view openShifted constantPrefix beforeFallback fixedNames zeroRun
  rw [veir_mask_small w 0 (Nat.two_pow_pos _)] at zeroVal
  have throughZero := throughShift.trans zeroStep
  obtain ⟨_, atFallback, fallbackStep, fallbackVal, _⟩ := overshiftSteps assembly withZero withFallback atShift ob w
    a zero fallback left zeroStep.view openZero finalExt constantPrefix fixedNames (throughZero.read lhs lhsLive)
    zeroVal zeroOld sameFallback
  have arithmeticProof := veir_shift_guarded_sound op w left count shiftOp lhsCanonical
  change (evalBin ob w left (mask w.bits safeCount)).map _ = _ at arithmeticProof
  rw [valid] at arithmeticProof
  have picked := Except.ok.inj arithmeticProof
  have tailSteps := zeroStep.trans fallbackStep
  have guardStill := (((wideZeroStep.trans selectStep).trans narrowStep).trans (shiftStep.trans tailSteps)).read
    guardVal guardOld
  obtain ⟨after, resultStep, value, _⟩ := executeSelect assembly (w := w)
    fallbackStep.view extension fixedNames resultRun guardStill (tailSteps.read shiftedValue rawOld) fallbackVal
  have chain := (throughShift.trans tailSteps).trans resultStep
  rw [truth_select] at value
  exact ⟨_, after, chain.steps, chain.view.point, chain.memory, value.trans (congrArg Except.ok picked)⟩

/-- A lowered source shift finishes with its BNIL value once both operand
    expressions have produced their canonical words. The footprint is limited
    to SSA instruction names allocated after the operands. -/
theorem veir_shift_after_operands_steps {blocks : Blocks} {setup body : VeIR.Output} {mod : VeIRModule}
    (assembly : BodyAssembly setup body mod blocks) (s mid operands t : VeIR.Output) (frame : VeIRCore.Frame)
    (base : Nat) (op : Binary) (lhs rhs : Expr) (w countWidth : Width) (a b result : Ref) (left count : UInt64)
    (point : AtPoint blocks operands frame) (opened : OpenPoint operands) (extension : OutputExtends t body)
    (pool : ConstantsDeclared operands) (constants : ConstantsLive setup frame.state)
    (constantPrefix : body.constantDecls.toList <+: setup.constantDecls.toList)
    (fixedNames : ∀ name w v, Instruction.bind name (.const w v) ∈ setup.constantDecls.toList →
      name.toList[1]? ≠ some 'v')
    (width : w.bits = lhs.width) (rhsWidth : countWidth.bits = rhs.width)
    (shiftOp : op = .shl ∨ op = .lshr ∨ op = .ashr)
    (leftValue : frame.state.integer w a = .ok left) (rightValue : frame.state.integer countWidth b = .ok count)
    (leftCanonical : left.toNat < 2^w.bits) (rightCanonical : count.toNat < 2^countWidth.bits)
    (leftLive : ∀ n, operands.nextName ≤ n → a.name ≠ s!"%v{n}")
    (rightLive : ∀ n, operands.nextName ≤ n → b.name ≠ s!"%v{n}")
    (emittedLeft : (VeIR.expression base lhs).run s = .ok (a, mid))
    (emittedRight : (VeIR.expression base rhs).run mid = .ok (b, operands))
    (built : (VeIR.expression base (.binary op lhs rhs)).run s = .ok (result, t)) :
    ∃ fuel after, ScopedSteps blocks mod.returnCount
      (fun name => ∃ n, operands.nextName ≤ n ∧ n < t.nextName ∧ name = s!"%v{n}") frame fuel after ∧
      AtPoint blocks t after ∧ after.state.memory = frame.state.memory ∧
      after.state.integer w result = .ok (evalBinary op w.bits left count) := by
  have choice : (op == .shl || op == .lshr || op == .ashr) = true := by
    rcases shiftOp with rfl | rfl | rfl <;> rfl
  have algebra : evalBinary op w.bits left count = shift op w.bits left count := by
    rcases shiftOp with rfl | rfl | rfl <;> rfl
  rw [VeIR.expression, StateT.run_bind, emittedLeft] at built
  have tail : ((VeIR.expression base rhs >>= fun right =>
      if op == .shl || op == .lshr || op == .ashr then VeIR.emitShift (VeIR.opcode op) lhs.width rhs.width a right
      else if op.comparison then VeIR.cmp (VeIR.predicate op) a right lhs.width
      else VeIR.bin (VeIR.opcode op) a right lhs.width).run mid) = .ok (result, t) := built
  rw [StateT.run_bind, emittedRight] at tail
  have emit : (VeIR.emitShift (VeIR.opcode op) w.bits countWidth.bits a b).run operands = .ok (result, t) := by
    rw [width, rhsWidth]
    simpa only [bind, Except.bind, choice, ite_true] using tail
  rw [algebra]
  cases mode : VeIR.shortShift countWidth.bits w.bits with
  | false =>
    exact veir_guarded_shift_steps assembly operands t frame op w countWidth a b result left count point opened
      extension pool constants constantPrefix fixedNames emit shiftOp mode leftValue rightValue leftCanonical rightCanonical
      leftLive rightLive
  | true =>
    simp only [VeIR.emitShift, mode, ite_true, StateT.run_bind] at emit
    obtain ⟨⟨arg, converted⟩, convertRun, shiftRun⟩ := veir_except_bind_ok emit
    obtain ⟨_, canShift⟩ := openConvert b countWidth.bits w.bits false _ _ _ opened convertRun
    obtain ⟨shiftExt, _⟩ := openBin (VeIR.opcode op) a arg w.bits _ _ _ canShift shiftRun
    obtain ⟨_, afterConvert, convertedSteps, operand, _⟩ := executeConvert assembly ⟨point, pool, constants⟩
      (shiftExt.trans extension) fixedNames convertRun rightValue rightCanonical rightLive
    have widthBound : 2^countWidth.bits ≤ w.bits := by
      simpa [VeIR.shortShift, Nat.shiftLeft_eq] using (Bool.and_eq_true_iff.mp mode).2
    have convertedCanonical := Nat.lt_trans (Nat.lt_of_lt_of_le rightCanonical widthBound) (Nat.lt_two_pow_self (n := w.bits))
    rw [veir_mask_small _ _ convertedCanonical] at operand
    have executed : evalBin (VeIR.opcode op) w left count = .ok (shift op w.bits left count) := by
      simpa only [veir_mask_small countWidth count rightCanonical] using
        veir_shift_fast_sound op w countWidth left count shiftOp mode
    obtain ⟨after, shiftedSteps, value, _⟩ := executeBin assembly convertedSteps.view extension fixedNames shiftRun
      (convertedSteps.read leftValue leftLive) operand executed
    have combined := convertedSteps.trans shiftedSteps
    exact ⟨_, after, combined.steps, combined.view.point, combined.memory, value⟩

end Silmaril.Proofs.Machine.BNIL.VeIRSound
