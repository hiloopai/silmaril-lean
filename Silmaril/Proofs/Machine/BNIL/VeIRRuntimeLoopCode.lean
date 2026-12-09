module

public import Silmaril.Proofs.Machine.BNIL.VeIRRuntimeRegionCode
import all Silmaril.Proofs.Machine.BNIL.VeIRRuntimeNormalize
import all Silmaril.Proofs.Machine.BNIL.VeIRRuntimeRegionCode
import all Silmaril.Proofs.Machine.BNIL.VeIRBuilder

@[expose] public section

namespace Silmaril.Proofs.Machine.BNIL.VeIRSound

open Silmaril.Machine.BNIL VeIRCore

def RuntimeTemp (name : String) : Prop := ∃ i : Nat, name = s!"%v{i}"

private theorem bits64 : w64.bits = 64 := rfl
private theorem bits8 : w8.bits = 8 := rfl

private theorem runtimeLiteral8_run (s : VeIR.Output) (n : UInt64) :
    (VeIR.constant n 8).run s = .ok (runtimeLiteral s w8 n) := runtimeLiteral_run s w8 n

private theorem memoryCmp8 (s : VeIR.Output) (op : Pred) (a b : Ref) :
    (VeIR.cmp op a b 8).run s = (VeIR.inst (.icmp op w8 a b)).run s := rfl

private theorem memorySelect64 (s : VeIR.Output) (c a b : Ref) :
    (VeIR.select c a b).run s = (VeIR.inst (.select c a b w64)).run s := rfl

private theorem memoryTrunc (s : VeIR.Output) (a : Ref) :
    (VeIR.convert a 64 8).run s = (VeIR.inst (.trunc w64 w8 a)).run s := rfl

private theorem memoryZext (s : VeIR.Output) (a : Ref) :
    (VeIR.convert a 8 64).run s = (VeIR.inst (.zext w8 w64 a)).run s := rfl

private theorem memoryStore (s : VeIR.Output) (a p : Ref) (ty : Element) :
    (VeIR.store a p ty).run s = .ok ((), {s with blocks := s.blocks.modify s.point fun b =>
      {b with body := b.body.push (.store ty a p)}}) := rfl

private theorem memoryFresh (s : VeIR.Output) (label : String) :
    (VeIR.fresh label).run s = .ok (s!"{label}{s.nextName}", {s with nextName := s.nextName + 1}) := rfl

private theorem allocateSame (s : RuntimeLiteralPool) (w : Width) (n : UInt64) :
    (s.allocate w n).2.allocate w n = ((s.allocate w n).1, (s.allocate w n).2) :=
  RuntimeLiteralPool.allocate_hit _ _ _ _ (RuntimeLiteralPool.allocated_here _ _ _)

attribute [local irreducible] RuntimeLiteralPool.allocate

local macro "normalize_loop_at" h:ident : tactic => `(tactic|
  simp (disch := (first
    | (simp [RuntimeLiteralPool.allocate_cache, bits64, bits8] <;> done)
    | decide)) only
    [StateT.run_bind, runtime_ok_bind, runtimeBegin_run, runtimeTerminate_run, memoryFresh,
      runtimeLit_run, runtimeLiteral64_run, runtimeLiteral8_run, runtimeBin64_run, runtimeCmp64_run,
      memoryCmp8, memorySelect64, memoryTrunc, memoryZext, memoryStore,
      allocateSame, RuntimeLiteralPool.allocate_known,
      veir_inst, VeIR.gepDyn, VeIR.load, VeIR.branch, VeIR.condBranch, Op.resultType,
      runtimeLiteral, RuntimeLiteralPool.output, Array.size_push, Array.size_modify,
      runtimeModify_last, modify_pushed, StateT.run_pure, runtime_except_pure,
      RuntimeLiteralPool.allocate_cache, Option.getD_some, bits64, bits8,
      Prod.mk.injEq, reduceCtorEq, ite_true, ite_false, Nat.add_assoc] at $h:ident)

local macro "locate_loop_literal" : tactic => `(tactic|
  first
  | with_reducible apply RuntimeLiteralPool.allocated_here
  | apply RuntimeLiteralPool.allocated_here
  | with_reducible apply RuntimeLiteralPool.allocate_keeps
  | apply RuntimeLiteralPool.allocate_keeps)

structure EmittedByteLoop (before after : VeIR.Output) where
  load : LoadLoopCode
  store : StoreLoopCode
  start : load.start = store.start
  head : load.head = store.head
  prep : load.prep = store.prep
  drafts : after.blocks = before.blocks ++ #[runtimeDraft load.start, runtimeDraft load.head,
    runtimeDraft load.prep.block, runtimeDraft store.put.block, runtimeDraft load.check, runtimeDraft load.load.block]
  loadTemps : ∀ n ∈ load.temporaryNames, RuntimeTemp n
  storeTemps : ∀ n ∈ [store.test] ++ store.prepNames ++ [store.shiftedName, store.byteName], RuntimeTemp n
  zero : after.constants[(64, (0 : UInt64))]? = some load.startZero
  prepZero : load.prep.zero = load.startZero
  one : after.constants[(64, (1 : UInt64))]? = some load.prep.one
  three : after.constants[(64, (3 : UInt64))]? = some load.prep.three
  init : after.constants[(8, (1 : UInt64))]? = some load.initOne
  storeZero : store.startZero = load.startZero
  storeInit : store.initOne = load.initOne
  resumes : after.resumes = before.resumes
  readyLabel : ∃ k : Nat, load.ready = s!"initialized{k}"
  testName : load.test = store.test

set_option maxHeartbeats 2500000 in
/-- Recover both byte-loop arms from their actual emitted instructions. -/
theorem veir_memoryLoop_emitted (s t : VeIR.Output) (run : VeIR.memoryLoop.run s = .ok ((), t)) :
    Nonempty (EmittedByteLoop s t) := by
  unfold VeIR.memoryLoop VeIR.isNonzero VeIR.requireInitialized at run
  normalize_loop_at run
  cases Except.ok.inj run
  clear run
  let p0 := (RuntimeLiteralPool.output s).allocate w64 0
  let p1 := ({p0.2 with nextName := p0.2.nextName + 1}).allocate w64 1
  let p3 := ({p1.2 with nextName := p1.2.nextName + 4}).allocate w64 3
  let pi := ({p3.2 with nextName := p3.2.nextName + 7}).allocate w8 1
  let prep : ByteStepCode := ⟨fun j =>
      (#[s!"%v{p1.2.nextName}", s!"%v{p1.2.nextName + 1}", s!"%v{p1.2.nextName + 2}", s!"%v{p1.2.nextName + 3}",
        s!"%v{p3.2.nextName}", s!"%v{p3.2.nextName + 1}", s!"%v{p3.2.nextName + 2}",
        s!"%v{p3.2.nextName + 3}", s!"%v{p3.2.nextName + 4}"] : Array String)[j.val], p0.1, p1.1, p3.1⟩
  let load : LoadLoopCode := ⟨p0.1, s!"%v{p0.2.nextName}", prep,
    s!"%v{pi.2.nextName}", s!"%v{pi.2.nextName + 1}", pi.1, s!"initialized{pi.2.nextName + 2}",
    s!"%v{pi.2.nextName + 3}", s!"%v{pi.2.nextName + 4}", s!"%v{pi.2.nextName + 5}", s!"%v{pi.2.nextName + 6}"⟩
  let store : StoreLoopCode := ⟨p0.1, s!"%v{p0.2.nextName}", prep,
    s!"%v{p3.2.nextName + 5}", s!"%v{p3.2.nextName + 6}", pi.1⟩
  have prepNames (j : Fin 9) : RuntimeTemp (prep.names j) := by
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => exact generated_value _
  refine ⟨⟨load, store, rfl, rfl, rfl, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, rfl, rfl, rfl, ⟨_, rfl⟩, rfl⟩⟩
  · rfl
  · intro n mem
    simp only [LoadLoopCode.temporaryNames, List.singleton_append, List.mem_cons, List.mem_append, List.mem_map,
      List.not_mem_nil, or_false] at mem
    rcases mem with (rfl | ⟨j, _, rfl⟩) | rfl | rfl | rfl | rfl | rfl | rfl
    · exact generated_value _
    · exact prepNames j
    all_goals exact generated_value _
  · intro n mem
    simp only [StoreLoopCode.prepNames, List.singleton_append, List.mem_cons, List.mem_append, List.mem_map,
      List.not_mem_nil, or_false] at mem
    rcases mem with (rfl | ⟨j, _, rfl⟩) | rfl | rfl
    · exact generated_value _
    · exact prepNames j
    all_goals exact generated_value _
  all_goals
    repeat' locate_loop_literal

/-- A selection of distinct emitted blocks inherits the module's SSA
    uniqueness, independently of their order in the selection. -/
theorem selectedRuntimeDefs_nodup {m : VeIRModule} {blocks : Blocks}
    (map : buildBlockMap m.blocks = .ok blocks) (global : (m.blocks.toList.flatMap VeIRCore.Block.definitions).Nodup)
    (selected : List VeIRCore.Block) (labels : (selected.map (·.label)).Nodup)
    (present : ∀ b ∈ selected, blocks[b.label]? = some b) :
    (selected.flatMap VeIRCore.Block.definitions).Nodup := by
  induction selected with
  | nil => exact List.nodup_nil
  | cons b tail ih =>
    obtain ⟨otherLabel, tailLabels⟩ := List.nodup_cons.mp labels
    have found := mapMember map b (present b List.mem_cons_self)
    apply List.nodup_append.mpr
    refine ⟨blockDefinitions_nodup global found, ih tailLabels (fun c hc => present c (List.mem_cons_of_mem _ hc)), ?_⟩
    intro n inHead name inTail same
    subst name
    obtain ⟨c, mem, defn⟩ := List.mem_flatMap.mp inTail
    have separate : b ≠ c := fun eq => otherLabel (eq ▸ List.mem_map_of_mem mem)
    exact separateBlockDefinitions global found (mapMember map c (present c (List.mem_cons_of_mem _ mem))) separate inHead defn

/-- A temporary name cannot collide with a differently prefixed fixed name. -/
theorem RuntimeTemp.neSecond {n key : String} (temp : RuntimeTemp n) (safe : key.toList[1]? ≠ some 'v') : n ≠ key := by
  obtain ⟨i, rfl⟩ := temp
  intro eq
  exact safe (eq ▸ nameSecond "%v" (toString i) 'v' rfl)

theorem RuntimeTemp.neConstant {n : String} (temp : RuntimeTemp n) (suffix : String) : n ≠ "%k" ++ suffix := by
  exact temp.neSecond (by rw [nameSecond "%k" suffix 'k' rfl]; decide)

private def LoopFixedName (key : String) : Prop :=
  key ≠ "%index" ∧ key ≠ "%accum" ∧ ∀ n, RuntimeTemp n → n ≠ key

private theorem loopFixed_second {key : String} {ch : Char} (h : key.toList[1]? = some ch)
    (idx : ch ≠ 'i') (acc : ch ≠ 'a') (temp : ch ≠ 'v') : LoopFixedName key :=
  ⟨differentSecond h (by rfl) idx, differentSecond h (by rfl) acc,
    fun _ t => t.neSecond (by rw [h]; exact fun e => temp (Option.some.inj e))⟩

private theorem loopFixed_runtime {key : String} (safe : RuntimePointerName key ∨ key ∈ accessInputNames) :
    LoopFixedName key := by
  have temp := fun n t => tempPreservedName (n := n) t safe
  rcases safe with (fixed | ⟨i, rfl | rfl | rfl⟩) | args
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at fixed
    rcases fixed with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide, temp⟩
  · exact loopFixed_second (nameSecond "%slot" (toString i) 's' rfl) (by decide) (by decide) (by decide)
  · exact loopFixed_second (nameSecond "%slot_init" (toString i) 's' rfl) (by decide) (by decide) (by decide)
  · exact loopFixed_second (nameSecond "%r" (toString i) 'r' rfl) (by decide) (by decide) (by decide)
  · simp only [accessInputNames, List.mem_cons, List.not_mem_nil, or_false] at args
    rcases args with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide, temp⟩

private theorem loopFixed_constant {key : String} (h : ∃ suffix, key = "%k" ++ suffix) : LoopFixedName key := by
  obtain ⟨suffix, rfl⟩ := h
  exact loopFixed_second (nameSecond "%k" suffix 'k' rfl) (by decide) (by decide) (by decide)

theorem RuntimeConstantForms.refName {setup : VeIR.Output} (forms : RuntimeConstantForms setup)
    {r : Ref} {w : Width} {v : UInt64} (constant : EntryConstant setup r w v) : ∃ suffix, r.name = "%k" ++ suffix := by
  obtain ⟨_, raw, decl, _⟩ := constant
  obtain ⟨suffix, _, _, eq⟩ := forms _ decl
  exact ⟨suffix, (Instruction.bind.inj eq).1⟩

private theorem byteInitConstant (setup : VeIR.Output) (declared : ConstantsDeclared setup) {r : Ref}
    (h : setup.constants[(8, (1 : UInt64))]? = some r) : EntryConstant setup r w8 1 := by
  obtain ⟨w, bits, typed, decl⟩ := declared _ _ _ h
  have same : w = w8 := by cases w; cases bits; rfl
  cases same
  exact ⟨typed, _, decl, by decide⟩

structure RuntimeLoops (setup : VeIR.Output) (blocks : Blocks) (event trap : VeIRCore.Block) where
  load : LoadLoopCode
  store : StoreLoopCode
  start : load.start = store.start
  startAt : blocks["accessStart"]? = some load.start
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
  loopFrame : ∀ n, RuntimePointerName n ∨ n ∈ accessInputNames → n ∉ load.writes ∧ n ∉ store.writes
  poolFrame : ∀ n w v, Instruction.bind n (.const w v) ∈ setup.constantDecls.toList → n ∉ load.writes ∧ n ∉ store.writes

set_option maxHeartbeats 1300000 in
/-- Lift the emitted loop blocks and its literal refs into the assembled module. -/
theorem veir_loop_certificates {setup s t : VeIR.Output} {m : VeIRModule} {blocks : Blocks} {event trap : VeIRCore.Block}
    (emitted : EmittedByteLoop s t)
    (map : buildBlockMap m.blocks = .ok blocks) (global : (m.blocks.toList.flatMap VeIRCore.Block.definitions).Nodup)
    (retains : ∀ b, runtimeDraft b ∈ t.blocks → blocks[b.label]? = some b)
    (declared : ConstantsDeclared setup) (forms : RuntimeConstantForms setup)
    (cache : ∀ (key : Nat × UInt64) (ref : Ref), t.constants[key]? = some ref → setup.constants[key]? = some ref)
    (eventAt : blocks["event"]? = some event) (eventArgs : event.args = [])
    (trapAt : blocks["trap"]? = some trap) (trapArgs : trap.args = []) :
    Nonempty (RuntimeLoops setup blocks event trap) := by
  let l := emitted.load
  let s := emitted.store
  have blocksPresent (b : VeIRCore.Block) (h : runtimeDraft b ∈ (#[runtimeDraft l.start, runtimeDraft l.head,
      runtimeDraft l.prep.block, runtimeDraft s.put.block, runtimeDraft l.check, runtimeDraft l.load.block] : Array VeIR.DraftBlock)) :
      blocks[b.label]? = some b := retains b (by rw [emitted.drafts]; exact Array.mem_append.mpr (.inr h))
  have startAt := blocksPresent l.start (by simp)
  have head := blocksPresent l.head (by simp)
  have prep := blocksPresent l.prep.block (by simp)
  have put := blocksPresent s.put.block (by simp)
  have check := blocksPresent l.check (by simp)
  have ready := blocksPresent l.load.block (by simp)
  have readyPrefix : ∃ k : Nat, l.ready = s!"initialized{k}" := emitted.readyLabel
  have labels : ([l.head, l.prep.block, l.check, l.load.block].map (·.label)).Nodup := by
    obtain ⟨k, eq⟩ := readyPrefix
    have different (other : String) (h : other.toList.head? ≠ some 'i') : l.ready ≠ other := by
      intro same
      apply h
      rw [← same, eq]
      change ("initialized" ++ toString k).toList.head? = some 'i'
      rw [String.toList_append]
      rfl
    have x := different "byteLoop" (by decide)
    have y := different "byteStep" (by decide)
    have z := different "getByte" (by decide)
    change ["byteLoop", "byteStep", "getByte", l.ready].Nodup
    simp [x.symm, y.symm, z.symm]
  have loadDistinct := selectedRuntimeDefs_nodup map global [l.head, l.prep.block, l.check, l.load.block] labels (by
    intro b found
    simp only [List.mem_cons, List.not_mem_nil, or_false] at found
    rcases found with rfl | rfl | rfl | rfl <;> assumption)
  have storeDistinct := selectedRuntimeDefs_nodup map global [l.head, l.prep.block, s.put.block] (by
    change ["byteLoop", "byteStep", "putByte"].Nodup; decide) (by
    intro b found
    simp only [List.mem_cons, List.not_mem_nil, or_false] at found
    rcases found with rfl | rfl | rfl <;> assumption)
  have ldefs : l.head.definitions = ["%index", "%accum", l.test] := rfl
  have pdefs : l.prep.block.definitions = (List.finRange 9).map l.prep.names := rfl
  have cdefs : l.check.definitions = [l.initName, l.initTest] := rfl
  have rdefs : l.load.block.definitions = [l.byteName, l.extendedName, l.bitsName, l.accumName] := rfl
  have sdefs : s.put.block.definitions = [s.shiftedName, s.byteName] := rfl
  have loadUnique : l.writes.Nodup := by
    have h : (["%index", "%accum"] ++ l.temporaryNames).Nodup := by
      simpa only [List.flatMap_cons, List.flatMap_nil, ldefs, pdefs, cdefs, rdefs, List.append_nil, List.append_assoc,
        LoadLoopCode.temporaryNames, List.cons_append, List.nil_append] using loadDistinct
    rw [LoadLoopCode.writes, List.nodup_append] at *
    exact ⟨h.2.1, h.1, fun _ a _ b eq => h.2.2 _ b _ a eq.symm⟩
  have storeUnique : s.writes.Nodup := by
    have sameTest : l.test = s.test := emitted.testName
    have samePrep : l.prep = s.prep := emitted.prep
    have spdefs : s.prep.block.definitions = (List.finRange 9).map s.prep.names := rfl
    have h : (["%index", "%accum"] ++ ([s.test] ++ s.prepNames ++ [s.shiftedName, s.byteName])).Nodup := by
      simpa only [List.flatMap_cons, List.flatMap_nil, ldefs, pdefs, sdefs, List.append_nil, List.append_assoc,
        StoreLoopCode.prepNames, List.cons_append, List.nil_append, samePrep, spdefs, sameTest] using storeDistinct
    rw [List.nodup_append] at h
    have swapped := List.nodup_append.mpr ⟨h.2.1, h.1, fun _ a _ b eq => h.2.2 _ b _ a eq.symm⟩
    simpa only [StoreLoopCode.writes, List.append_assoc, List.cons_append, List.nil_append] using swapped
  have stable (n : String) (safe : LoopFixedName n) : n ∉ l.writes ∧ n ∉ s.writes := by
    refine ⟨?_, ?_⟩ <;> intro hit
    · rw [LoadLoopCode.writes, List.mem_append] at hit
      rcases hit with tmp | tail
      · exact safe.2.2 n (emitted.loadTemps n tmp) rfl
      · simp [safe.1, safe.2.1] at tail
    · have eq : s.writes = ([s.test] ++ s.prepNames ++ [s.shiftedName, s.byteName]) ++ ["%index", "%accum"] := by
        simp only [StoreLoopCode.writes, List.append_assoc]; rfl
      rw [eq, List.mem_append] at hit
      rcases hit with tmp | tail
      · exact safe.2.2 n (emitted.storeTemps n tmp) rfl
      · simp [safe.1, safe.2.1] at tail
  have zero := constantOperand setup declared (cache _ _ emitted.zero)
  have zprep : EntryConstant setup l.prep.zero w64 0 := emitted.prepZero.symm ▸ zero
  have one := constantOperand setup declared (cache _ _ emitted.one)
  have three := constantOperand setup declared (cache _ _ emitted.three)
  have initOne := byteInitConstant setup declared (cache _ _ emitted.init)
  have zeroStore : EntryConstant setup s.startZero w64 0 := emitted.storeZero.symm ▸ zero
  have prepZeroStore : EntryConstant setup s.prep.zero w64 0 := emitted.prep ▸ zprep
  have oneStore : EntryConstant setup s.prep.one w64 1 := emitted.prep ▸ one
  have threeStore : EntryConstant setup s.prep.three w64 3 := emitted.prep ▸ three
  have initStore : EntryConstant setup s.initOne w8 1 := emitted.storeInit.symm ▸ initOne
  have litSafe {r w v} (h : EntryConstant setup r w v) : LoopFixedName r.name :=
    loopFixed_constant (forms.refName h)
  have named (n : String) (h : n ∈ ["%width", "%little", "%op", "%data", "%resolved", "%resolvedInit"]) : LoopFixedName n := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> exact loopFixed_second rfl (by decide) (by decide) (by decide)
  refine ⟨⟨l, s, emitted.start, startAt, ⟨head, prep, check, ready, eventAt, eventArgs, trapAt, trapArgs, loadUnique, ?_⟩,
    ⟨emitted.head ▸ head, emitted.prep ▸ prep, put, eventAt, eventArgs, storeUnique, ?_⟩,
    zero, zprep, one, three, initOne, zeroStore, prepZeroStore, oneStore, threeStore, initStore,
    fun n h => stable n (loopFixed_runtime h), ?_⟩⟩
  · intro r h
    simp only [LoadLoopCode.fixedRefs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (stable _ (litSafe zprep)).1
    · exact (stable _ (litSafe one)).1
    · exact (stable _ (litSafe three)).1
    · exact (stable _ (litSafe initOne)).1
    all_goals exact (stable _ (named _ (by decide))).1
  · intro r h
    simp only [StoreLoopCode.fixedRefs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (stable _ (litSafe prepZeroStore)).2
    · exact (stable _ (litSafe oneStore)).2
    · exact (stable _ (litSafe threeStore)).2
    · exact (stable _ (litSafe initStore)).2
    all_goals exact (stable _ (named _ (by decide))).2
  · intro n w v declaration
    obtain ⟨suffix, _, _, eq⟩ := forms _ declaration
    exact stable n (loopFixed_constant ⟨suffix, (Instruction.bind.inj eq).1⟩)

end Silmaril.Proofs.Machine.BNIL.VeIRSound
