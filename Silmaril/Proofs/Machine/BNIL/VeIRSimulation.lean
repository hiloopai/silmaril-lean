module

public import Silmaril.Proofs.Machine.BNIL.VeIRCFG
public import Silmaril.Proofs.Machine.BNIL.VeIRSource
public import Silmaril.Proofs.Machine.BNIL.VeIRWire

public section

namespace Silmaril.Proofs.Machine.BNIL.VeIRSound

open Silmaril.Machine.BNIL VeIRCore

/-- A cache hit reuses the existing SSA reference without emitting a load. -/
theorem veir_readLocal_cacheHit (s : VeIR.Output) (slot : Nat) (r : Ref)
    (hit : s.localValues[slot]? = some r) :
    (VeIR.readLocal slot).run s = .ok (r, s) := by
  unfold VeIR.readLocal
  rw [StateT.run_bind, StateT.run_get]
  simp [hit]
  rfl

/-- The builder starts a block with no cached SSA references. -/
theorem veir_begin_clears_cache (s : VeIR.Output) (label : String) (args : List Ref) :
    ((VeIR.begin label args).run s).map (fun (_, out) => out.localValues) = .ok {} := by
  rfl

theorem veir_reserveLocals (s : VeIR.Output) (size : Nat) :
    (VeIR.reserveLocals size).run s = .ok (s.nextSlot, {s with nextSlot := s.nextSlot + size}) := by
  rfl

theorem veir_fresh (s : VeIR.Output) (tag : String) :
    (VeIR.fresh tag).run s = .ok (s!"{tag}{s.nextName}", {s with nextName := s.nextName + 1}) := by
  rfl

/-- A cache hit that is already at the word width needs no target steps. The
    cached SSA value must agree with the source slot in the current frame. -/
theorem veir_cached_word (s : VeIR.Output) (target : VeIRCore.State) (locals : Array (Option UInt64))
    (base slot : Nat) (ref : Ref) (value : UInt64)
    (cached : s.localValues[base + slot]? = some ref)
    (related : target.integer w64 ref = .ok value)
    (source : locals[slot]? = some (some value)) :
    (VeIR.expression base (.var 64 slot)).run s = .ok (ref, s) ∧
    (target.integer w64 ref = eval locals (.var 64 slot)) := by
  constructor
  · rw [VeIR.expression, StateT.run_bind, veir_readLocal_cacheHit _ _ _ cached]
    rfl
  · have canonical := veir_mask_small w64 value (UInt64.toNat_lt value)
    change mask 64 value = value at canonical
    rw [eval, source]
    change target.integer w64 ref = Except.ok (mask 64 value)
    rw [canonical]
    exact related

/-- Emitting an instruction binds one fresh SSA name at the active block. -/
theorem veir_inst (s : VeIR.Output) (op : Op) :
    let name := s!"%v{s.nextName}"
    (VeIR.inst op).run s = .ok (⟨name, op.resultType⟩, {s with
      nextName := s.nextName + 1
      blocks := s.blocks.modify s.point fun b => {b with body := b.body.push (.bind name op)}}) := by
  rfl

/-- For a narrow cached read, the emitted truncation produces precisely the
    source's masked slot value. The associated builder adds exactly that
    binding and leaves the cache and allocated slots intact. -/
theorem veir_cached_narrow (s : VeIR.Output) (target : VeIRCore.State) (locals : Array (Option UInt64))
    (base slot : Nat) (w : Width) (ref : Ref) (value : UInt64) (small : w.bits < 64)
    (cached : s.localValues[base + slot]? = some ref)
    (related : target.integer w64 ref = .ok value)
    (source : locals[slot]? = some (some value)) :
    let name := s!"%v{s.nextName}"
    let op := Op.trunc w64 w ref
    (VeIR.expression base (.var w.bits slot)).run s = (VeIR.inst op).run s ∧
    (match eval locals (.var w.bits slot) with
      | .ok emitted => execInstruction target (.bind name op) =
          .ok {target with values := target.values.insert name (.int w emitted)}
      | .error _ => False) := by
  constructor
  · rw [VeIR.expression, StateT.run_bind, veir_readLocal_cacheHit _ _ _ cached]
    have checked : Width.checked w.bits = .ok w := by
      cases w with
      | mk bits pos le => simp [Width.checked, pos, le]
    have other : ¬64 = w.bits := by omega
    have checked64 : Width.checked 64 = .ok w64 := rfl
    simp only [VeIR.convert, other, Bool.false_eq_true, beq_iff_eq, checked64, checked, small, ite_false, ite_true]
    rfl
  · have larger : w.bits < w64.bits := small
    simp [eval, source, execInstruction, evalOp, related, larger, bind, Except.bind, pure, Except.pure]

private theorem veir_constant_blocks (s t : VeIR.Output) (n : UInt64) (w : Nat) (r : Ref)
    (h : (VeIR.constant n w).run s = .ok (r, t)) : t.blocks = s.blocks ∧ t.point = s.point := by
  unfold VeIR.constant at h
  rw [StateT.run_bind, StateT.run_get] at h
  simp only [pure, Except.pure, bind, Except.bind] at h
  cases hit : s.constants[(w, n)]? with
  | some _ =>
    rw [hit] at h
    cases Except.ok.inj h
    exact ⟨rfl, rfl⟩
  | none =>
    rw [hit] at h
    cases checked : Width.checked w with
    | error _ => rw [checked] at h; cases h
    | ok _ =>
      rw [checked] at h
      cases Except.ok.inj h
      exact ⟨rfl, rfl⟩

private theorem veir_instance_current_block (s t : VeIR.Output) (op : Op) (r : Ref)
    (before : VeIR.DraftBlock) (openBlock : s.blocks[s.point]? = some before)
    (run : (VeIR.inst op).run s = .ok (r, t)) :
    t.point = s.point ∧ r.ty = op.resultType ∧
    t.blocks[t.point]? = some {before with body := before.body.push (.bind r.name op)} := by
  rw [veir_inst] at run
  cases Except.ok.inj run
  refine ⟨rfl, rfl, ?_⟩
  simp [Array.getElem?_modify, openBlock]

/-- The initialization builder emits exactly a flag load, its test, and the
    branch to a fresh empty continuation or the shared trap block. -/
theorem veir_initialized_emitted (s t : VeIR.Output) (ptr : Ref) (before : VeIR.DraftBlock)
    (current : s.blocks[s.point]? = some before)
    (built : (VeIR.requireInitialized ptr).run s = .ok ((), t)) :
    ∃ (flag one test : Ref) (label : String),
      flag.ty = .int w8 ∧ test.ty = .int w1 ∧ t.point ≠ s.point ∧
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
  refine ⟨flag, one, test, s!"initialized{tested.nextName}", flagType, testType, ?_, ?_, ?_⟩
  · change (tested.blocks.modify _ _).size ≠ s.point
    rw [Array.size_modify, ← samePoint]
    omega
  · rw [← samePoint]
    change ((tested.blocks.modify tested.point _).push _)[tested.point]? = _
    rw [Array.getElem?_push_lt (by simpa using bound), ← Array.getElem?_eq_getElem (by simpa using bound)]
    simp [Array.getElem?_modify, testBody]
  · exact Array.getElem?_push_size

/-- An uncached ordinary local has a closed initialization guard followed by
    exactly one data load in the success continuation. Only that load enters
    the cache, and cache entries from the dominating block remain available. -/
theorem veir_uncached_local_emitted (s t : VeIR.Output) (slot : Nat) (r : Ref)
    (before : VeIR.DraftBlock) (current : s.blocks[s.point]? = some before)
    (uncached : s.localValues[slot]? = none) (localSlot : s.firstLocalSlot ≤ slot)
    (built : (VeIR.readLocal slot).run s = .ok (r, t)) :
    ∃ (flag one test : Ref) (label : String),
      flag.ty = .int w8 ∧ test.ty = .int w1 ∧ r.ty = .int w64 ∧ t.point ≠ s.point ∧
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
  obtain ⟨flag, one, test, label, htFlag, htTest, points, old, ready⟩ :=
    veir_initialized_emitted s checked _ before current guard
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
  refine ⟨flag, one, test, label, htFlag, htTest, typed, points, ?_, afterLoad, rfl⟩
  simpa [Array.getElem?_modify, points] using old

/-- The local-read lowering's closed guard and the first instruction of its
    success continuation occur in the interpreter's final block map. -/
theorem veir_uncached_local_in_map (s t setup body : VeIR.Output) (slot n : Nat) (r : Ref)
    (before : VeIR.DraftBlock) (current : s.blocks[s.point]? = some before)
    (uncached : s.localValues[slot]? = none) (localSlot : s.firstLocalSlot ≤ slot)
    (built : (VeIR.readLocal slot).run s = .ok (r, t))
    (m : VeIRModule) (blocks : Blocks) (header : 0 < setup.blocks.size)
    (ext : OutputExtends t body) (finished : VeIR.finishModule setup body n = .ok m)
    (mapped : buildBlockMap m.blocks = .ok blocks) :
    ∃ (flag one test : Ref) (label : String) (ready : VeIRCore.Block),
      flag.ty = .int w8 ∧ test.ty = .int w1 ∧ r.ty = .int w64 ∧
      blocks[before.label]? = some ⟨before.label, before.args,
        before.body.push (.bind flag.name (.load .i8 (VeIR.ptrRef s!"%slot_init{slot}")))
          |>.push (.bind test.name (.icmp .eq w8 flag one)),
        .condBr test ⟨label, []⟩ ⟨"trap", []⟩⟩ ∧
      blocks[label]? = some ready ∧ ready.args = [] ∧
      ready.body[0]? = some (.bind r.name (.load .i64 (VeIR.ptrRef s!"%slot{slot}"))) := by
  obtain ⟨flag, one, test, label, flagTy, testTy, rTy, _, guard, cont, _⟩ :=
    veir_uncached_local_emitted s t slot r before current uncached localSlot built
  obtain ⟨_, guardMap, _, _, guardEq⟩ :=
    veir_finish_body_prefix t setup body m n s.point _ blocks header ext guard finished mapped
  obtain ⟨ready, readyMap, noArgs, loads, _⟩ :=
    veir_finish_body_prefix t setup body m n t.point _ blocks header ext cont finished mapped
  rw [guardEq _ rfl] at guardMap
  exact ⟨flag, one, test, label, ready, flagTy, testTy, rTy, guardMap, readyMap, noArgs, loads 0 _ rfl⟩

/-- Runtime values for hoisted constants after the entry code has executed. -/
def ConstantsLive (out : VeIR.Output) (state : VeIRCore.State) : Prop :=
  ∀ (name : String) (w : Width) (word : UInt64),
    Instruction.bind name (.const w word) ∈ out.constantDecls.toList →
    state.integer w ⟨name, .int w⟩ = .ok (mask w.bits word)

/-- Literal lowering contributes no runtime expression instructions. It
    produces a reference to the appropriately masked entry constant. -/
theorem veir_expression_literal_sound (s t : VeIR.Output) (target : VeIRCore.State)
    (vars : Array (Option UInt64)) (base bits : Nat) (value : UInt64) (ref : Ref)
    (pool : ConstantsDeclared s) (live : ConstantsLive t target)
    (lowered : (VeIR.expression base (.literal bits value)).run s = .ok (ref, t)) :
    t.blocks = s.blocks ∧ t.point = s.point ∧
      ∃ w : Width, w.bits = bits ∧ ref.ty = .int w ∧ target.integer w ref = eval vars (.literal bits value) := by
  change (VeIR.constant (mask bits value) bits).run s = .ok (ref, t) at lowered
  have unchanged := veir_constant_blocks _ _ _ _ _ lowered
  obtain ⟨pool', indexed⟩ := veir_constant_declared _ _ _ _ _ pool lowered
  obtain ⟨w, width, typed, bindRef⟩ := pool' _ _ _ indexed
  refine ⟨unchanged.1, unchanged.2, w, width, typed, ?_⟩
  have word := live _ _ _ bindRef
  cases ref with
  | mk name typ =>
    change typ = .int w at typed
    subst typ
    rw [width] at word
    have idempotent : mask bits (mask bits value) = mask bits value := by
      rw [← width]
      exact veir_mask_small w _ (veir_mask_bound _ _)
    simpa only [eval, pure, Except.pure, idempotent] using word

/-- Compose a per-transition simulation across a source prefix. A bound on
    the final trace suffices for each intermediate target fragment. Both the
    return and the trap proof can use this lemma before their terminal step. -/
theorem veir_follow_sourceSteps {p : Program} {layout : MemoryLayout} {tag : UInt64}
    (blocks : Blocks) (returns capacity : Nat)
    (related : SourceConfig → VeIRCore.Frame → Prop)
    (advance : ∀ src next target,
      sourceStep p layout tag src = .ok (.next next) → related src target →
      next.state.trace.size ≤ capacity →
      ∃ fuel last, Steps blocks returns target fuel last ∧ related next last)
    {first last : SourceConfig} {sourceFuel : Nat} (start : VeIRCore.Frame)
    (sourcePrefix : SourceSteps p layout tag first sourceFuel last)
    (fits : last.state.trace.size ≤ capacity) (matched : related first start) :
    ∃ fuel finish, Steps blocks returns start fuel finish ∧ related last finish := by
  induction sourcePrefix generalizing start with
  | refl => exact ⟨0, start, .refl _, matched⟩
  | next one tail ih =>
    have midFits := Nat.le_trans tail.trace_mono fits
    obtain ⟨_, targetMid, prefixSteps, relatedMid⟩ := advance _ _ _ one matched midFits
    obtain ⟨_, _, suffixSteps, relatedEnd⟩ := ih targetMid fits relatedMid
    exact ⟨_, _, prefixSteps.trans suffixSteps, relatedEnd⟩

theorem veir_disjoint_slots (base count caller callee : Nat) (h : caller < count) :
    base + caller < (base + count) + callee := by omega

/-- Static data from successful lowering. The front-end bounds and the
    actual builder outputs are shared by the entry, activation and exit proofs. -/
structure LoweringPlan (p : Program) (layout : MemoryLayout) (calls : List Invocation) (capacity : Nat)
    (m : VeIRModule) (setup body : VeIR.Output) (refs : List Ref) : Prop where
  layoutValid : layout.valid = true
  programValid : p.validate = .ok ()
  bytesFit : layout.totalSize < 2 ^ 63
  traceFits : capacity * 3 < 2 ^ 60
  callsFit : calls.length < 2 ^ 55
  slotsFit : body.nextSlot < 2 ^ 60
  resumesFit : body.resumes.size < 2 ^ 64
  runtime : (VeIR.runtime p layout calls capacity).run
    {firstLocalSlot := VeIR.firstReturnSlot + calls.length, nextSlot := VeIR.firstReturnSlot + calls.length} = .ok (refs, body)
  header : (VeIR.header layout body.nextSlot capacity (if calls.isEmpty then "finish" else "invoke0")).run
    {body with blocks := #[], localValues := {}} = .ok ((), setup)
  assembly : VeIR.finishModule setup body refs.length = .ok m

theorem veir_lower_plan (p : Program) (layout : MemoryLayout) (calls : List Invocation) (capacity : Nat)
    (m : VeIRModule) (lowered : VeIR.lower p layout calls capacity = .ok m) :
    ∃ setup body refs, LoweringPlan p layout calls capacity m setup body refs := by
  unfold VeIR.lower at lowered
  by_cases valid : layout.valid = true
  · simp only [valid, ite_true] at lowered
    by_cases fits : (decide (layout.totalSize < 2 ^ 63) && decide (capacity * 3 < 2 ^ 60) &&
        decide (calls.length < 2 ^ 55)) = true
    · simp only [fits, ite_true] at lowered
      obtain ⟨unitValue, checked, todo⟩ := veir_except_bind_ok lowered
      cases unitValue
      obtain ⟨⟨refs, body⟩, runtime, todo⟩ := veir_except_bind_ok todo
      by_cases small : (decide (body.nextSlot < 2 ^ 60) && decide (body.resumes.size < 2 ^ 64)) = true
      · simp only [small, ite_true] at todo
        obtain ⟨⟨headerValue, setup⟩, header, finished⟩ := veir_except_bind_ok todo
        cases headerValue
        obtain ⟨⟨bytes, trace⟩, invocations⟩ := by simpa only [Bool.and_eq_true, decide_eq_true_eq] using fits
        obtain ⟨slots, resumes⟩ := by simpa only [Bool.and_eq_true, decide_eq_true_eq] using small
        exact ⟨setup, body, refs, valid, checked, bytes, trace, invocations, slots, resumes, runtime, header, finished⟩
      · simp only [small] at todo
        cases todo
    · simp only [fits] at lowered
      cases lowered
  · simp only [valid] at lowered
    cases lowered

end Silmaril.Proofs.Machine.BNIL.VeIRSound
