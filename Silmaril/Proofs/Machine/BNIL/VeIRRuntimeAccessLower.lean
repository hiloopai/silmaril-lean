module

public import Silmaril.Proofs.Machine.BNIL.VeIRRuntimeEventCode
import all Silmaril.Proofs.Machine.BNIL.VeIRRuntimeBuilder
import all Silmaril.Proofs.Machine.BNIL.VeIRBuilder
import all Silmaril.Proofs.Machine.BNIL.VeIRRuntimeRegionCode

@[expose] public section

namespace Silmaril.Proofs.Machine.BNIL.VeIRSound

open Silmaril.Machine.BNIL VeIRCore

private def KeepsResumes {α : Type} (emit : VeIR.Emit α) : Prop :=
  ∀ s x t, emit.run s = .ok (x, t) → t.resumes = s.resumes

private theorem resumeBind {α β : Type} {a : VeIR.Emit α} {b : α → VeIR.Emit β}
    (ha : KeepsResumes a) (hb : ∀ x, KeepsResumes (b x)) : KeepsResumes (a >>= b) := by
  intro s x t ran
  rw [StateT.run_bind] at ran
  obtain ⟨⟨y, mid⟩, first, last⟩ := veir_except_bind_ok ran
  exact (hb y mid x t last).trans (ha s y mid first)

private theorem resumePure {α : Type} (x : α) : KeepsResumes (pure x) := by
  intro s _ _ ran
  cases Except.ok.inj ran
  rfl

private theorem resumeGet : KeepsResumes (get : VeIR.Emit VeIR.Output) := by
  intro s _ _ ran
  cases Except.ok.inj ran
  rfl

private theorem resumeLift {α : Type} (x : Except String α) : KeepsResumes (liftM x) := by
  intro s _ _ ran
  cases x with
  | error => cases ran
  | ok => cases Except.ok.inj ran; rfl

private theorem resumeModify (f : VeIR.Output → VeIR.Output) (kept : ∀ s, (f s).resumes = s.resumes) :
    KeepsResumes (modify f) := by
  intro s _ _ ran
  cases Except.ok.inj ran
  exact kept s

private theorem resumeBegin (label : String) (args : List Ref) : KeepsResumes (VeIR.begin label args) := by
  intro s _ _ ran
  cases Except.ok.inj ran
  rfl

private theorem resumeFresh (label : String) : KeepsResumes (VeIR.fresh label) := by
  intro s _ _ ran
  cases Except.ok.inj ran
  rfl

private theorem resumeTerminate (term : Terminator) : KeepsResumes (VeIR.terminate term) := resumeModify _ fun _ => rfl

private theorem resumeInst (op : Op) : KeepsResumes (VeIR.inst op) := by
  intro s _ _ ran
  rw [veir_inst] at ran
  cases Except.ok.inj ran
  rfl

private theorem resumeConstant (n : UInt64) (w : Nat) : KeepsResumes (VeIR.constant n w) := by
  unfold VeIR.constant
  refine resumeBind resumeGet fun _ => ?_
  split
  · exact resumePure _
  · exact resumeBind (resumeLift _) fun _ => resumeBind (resumeFresh _) fun _ =>
      resumeBind (resumeModify _ fun _ => rfl) fun _ => resumePure _

private theorem resumeConvert (r : Ref) (src dst : Nat) (signed : Bool) : KeepsResumes (VeIR.convert r src dst signed) := by
  unfold VeIR.convert
  split
  · exact resumePure _
  · exact resumeBind (resumeLift _) fun _ => resumeBind (resumeLift _) fun _ => resumeInst _

private theorem resumeGepOp (p : Ref) (e : Element) (i : Nat) : KeepsResumes (VeIR.gepOp p e i) := by
  unfold VeIR.gepOp VeIR.lit
  split
  · exact resumePure _
  · exact resumeBind (resumeConstant _ _) fun _ => resumePure _

private theorem resumeForIn {α β : Type} (xs : List α) (init : β) (f : α → β → VeIR.Emit (ForInStep β))
    (preserves : ∀ x ∈ xs, ∀ b, KeepsResumes (f x b)) : KeepsResumes (forIn xs init f) := by
  induction xs generalizing init with
  | nil => exact resumePure _
  | cons head tail ih =>
    rw [List.forIn_cons]
    refine resumeBind (preserves head List.mem_cons_self _) fun r => ?_
    cases r with
    | done => exact resumePure _
    | yield b => exact ih b fun x h => preserves x (List.mem_cons_of_mem _ h)

private theorem resumeRange {β : Type} (r : Std.Legacy.Range) (init : β) (f : Nat → β → VeIR.Emit (ForInStep β))
    (preserves : ∀ i b, KeepsResumes (f i b)) : KeepsResumes (forIn r init f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact resumeForIn _ _ _ (fun i _ => preserves i)

private theorem resumeMap {α β : Type} (xs : List α) (f : α → VeIR.Emit β)
    (preserves : ∀ x, KeepsResumes (f x)) : KeepsResumes (xs.mapM f) := by
  induction xs with
  | nil => exact resumePure _
  | cons head tail ih =>
    rw [List.mapM_cons]
    exact resumeBind (preserves head) fun _ => resumeBind ih fun _ => resumePure _


local macro "resume_step" : tactic => `(tactic| first
  | with_reducible assumption
  | with_reducible apply resumeBind
  | with_reducible apply resumeForIn
  | with_reducible apply resumeRange
  | with_reducible apply resumeMap
  | with_reducible apply resumePure
  | with_reducible apply resumeGet
  | with_reducible apply resumeLift
  | with_reducible apply resumeConstant
  | with_reducible apply resumeBegin
  | with_reducible apply resumeInst
  | with_reducible apply resumeTerminate
  | with_reducible apply resumeGepOp
  | with_reducible apply resumeConvert
  | with_reducible exact resumeModify _ (fun _ => rfl)
  | with_reducible intro _
  | split
  | dsimp only)

private theorem resumeInitialized (ptr : Ref) : KeepsResumes (VeIR.requireInitialized ptr) := by
  unfold VeIR.requireInitialized VeIR.load VeIR.cmp VeIR.condBranch
  repeat' first | with_reducible apply resumeFresh | resume_step

private theorem resumeRead (i : Nat) : KeepsResumes (VeIR.readLocal i) := by
  unfold VeIR.readLocal VeIR.load
  repeat' first | with_reducible apply resumeInitialized | resume_step

private theorem resumeWire (layout : MemoryLayout) (calls cap : Nat) : KeepsResumes (VeIR.resultWire layout calls cap) := by
  unfold VeIR.resultWire VeIR.load VeIR.gep VeIR.cmp VeIR.select VeIR.lit
  repeat' first | with_reducible apply resumeRead | resume_step

private theorem resumeDispatch (label : String) (tree : VeIR.Dispatch) : KeepsResumes (VeIR.emitDispatch label tree) :=
  resumeModify _ fun _ => rfl

private theorem closedResume {tree : VeIR.Dispatch} {label : String} {n : String}
    (safe : n.toList[1]? ≠ some 'd') : DispatchPreserved tree label n := by
  induction tree generalizing label with
  | leaf target =>
    intro b mem
    simp only [VeIR.Dispatch.blocks, List.mem_singleton] at mem
    subst b
    simp [VeIRCore.Block.definitions, VeIR.Dispatch.entryBlock]
  | split pivot left right ihl ihr =>
    intro b mem
    simp only [VeIR.Dispatch.blocks, List.mem_cons, List.mem_append] at mem
    rcases mem with rfl | l | r
    · have pivotName : (VeIR.Dispatch.pivotRef label).name.toList[1]? = some 'd' := nameSecond "%dp_" label 'd' rfl
      have testName : (VeIR.Dispatch.testRef label).name.toList[1]? = some 'd' := nameSecond "%dt_" label 'd' rfl
      change n ∉ [(VeIR.Dispatch.pivotRef label).name, (VeIR.Dispatch.testRef label).name]
      intro hit
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with hit | hit
      · exact safe (hit.symm ▸ pivotName)
      · exact safe (hit.symm ▸ testName)
    · exact ihl _ l
    · exact ihr _ r

private theorem pointerNotDispatch {n : String} (known : RuntimePointerName n) : n.toList[1]? ≠ some 'd' := by
  rcases known with fixed | ⟨i, rfl | rfl | rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at fixed
    rcases fixed with rfl | rfl | rfl | rfl <;> decide
  · change ("%slot" ++ toString i).toList[1]? ≠ some 'd'
    rw [nameSecond "%slot" (toString i) 's' rfl]; decide
  · change ("%slot_init" ++ toString i).toList[1]? ≠ some 'd'
    rw [nameSecond "%slot_init" (toString i) 's' rfl]; decide
  · change ("%r" ++ toString i).toList[1]? ≠ some 'd'
    rw [nameSecond "%r" (toString i) 'r' rfl]; decide

/-- Recover the runtime's real subruns with their shared resume table. -/
private theorem memorySchedule (layout : MemoryLayout) (cap : Nat) (before after : VeIR.Output)
    (nonempty : layout.regions.isEmpty = false) (run : (VeIR.memoryRuntime layout cap).run before = .ok ((), after)) :
    ∃ entry regions loop event offset,
      entry.firstLocalSlot = before.firstLocalSlot ∧
      (forIn layout.regions.zipIdx 0 (emitRegion layout)).run entry = .ok (offset, regions) ∧
      VeIR.memoryLoop.run regions = .ok ((), loop) ∧ (VeIR.emitEvent cap).run loop = .ok ((), event) ∧
      (VeIR.emitDispatch "dispatch" (VeIR.Dispatch.build event.resumes 0 event.resumes.size)).run event = .ok ((), after) := by
  let openAccess : VeIR.DraftBlock := ⟨"access", (accessEntry layout).args, #[], none⟩
  let started : VeIR.Output := {before with
    blocks := before.blocks.push openAccess
    point := before.blocks.size
    localValues := {}}
  let entry : VeIR.Output := {started with
    blocks := started.blocks.modify started.point fun b => {b with term := some (.br ⟨"region0", []⟩)}}
  have enter : (VeIR.begin "access" (accessEntry layout).args).run before = .ok ((), started) := rfl
  have branch : (VeIR.branch "region0").run started = .ok ((), entry) := rfl
  unfold VeIR.memoryRuntime at run
  dsimp only [accessEntry] at enter
  rw [StateT.run_bind, enter] at run
  simp only [runtime_ok_bind, nonempty, Bool.false_eq_true, ite_false] at run
  rw [StateT.run_bind, branch, runtime_ok_bind, StateT.run_bind] at run
  obtain ⟨⟨offset, regions⟩, hs, rest⟩ := veir_except_bind_ok run
  rw [StateT.run_bind] at rest
  obtain ⟨⟨_, loop⟩, hl, rest⟩ := veir_except_bind_ok rest
  rw [StateT.run_bind] at rest
  obtain ⟨⟨_, event⟩, he, rest⟩ := veir_except_bind_ok rest
  exact ⟨entry, regions, loop, event, offset, rfl, hs, hl, he, rest⟩

private theorem emitRegionsExtends (layout : MemoryLayout) (items : List (MemRegion × Nat)) (offset : Nat) :
    BuilderEffect (forIn items offset (emitRegion layout)) := by
  apply effectForIn
  intro ⟨r, i⟩ _ off
  exact effectBind (effectRegion r i off _) (fun _ => effectPure _)

private theorem runtimeEpilogueResumes (layout : MemoryLayout) (calls cap : Nat)
    (cut beginOut wireOut body : VeIR.Output) (refs : List Ref)
    (begun : (VeIR.begin "finish").run cut = .ok ((), beginOut))
    (built : (VeIR.resultWire layout calls cap).run beginOut = .ok (refs, wireOut))
    (closed : (VeIR.terminate (.ret refs)).run wireOut = .ok ((), body)) : body.resumes = cut.resumes :=
  (resumeTerminate _ _ _ _ closed).trans ((resumeWire _ _ _ _ _ _ built).trans (resumeBegin _ _ _ _ _ begun))

private theorem accessEpilogue (p : Program) (layout : MemoryLayout) (calls : List Invocation) (cap : Nat)
    (body : VeIR.Output) (refs : List Ref)
    (runtime : (VeIR.runtime p layout calls cap).run
      {firstLocalSlot := VeIR.firstReturnSlot + calls.length, nextSlot := VeIR.firstReturnSlot + calls.length} = .ok (refs, body)) :
    ∃ before cut : VeIR.Output,
      before.firstLocalSlot = VeIR.firstReturnSlot + calls.length ∧
      (if before.resumes.isEmpty then cut = before else (VeIR.memoryRuntime layout cap).run before = .ok ((), cut)) ∧
      body.resumes = cut.resumes ∧ OutputExtends cut body ∧ RuntimeBuilderExtends cut body := by
  obtain ⟨preTrap, before, cut, opened, wired, prefixExt, trap, _, _, memory, begun, built, closed⟩ :=
    runtimeExitParts p layout calls cap _ body refs runtime
  have each : RuntimeBuilderExtends preTrap before :=
    effectApplied trap (effectBind (effectBegin _ _) fun _ =>
      effectBind (effectLit _) fun word => effectBind (effectWriteLocal _ word) fun _ => effectBranch _ _)
  have openPoint : OpenPoint opened := by
    cases Except.ok.inj begun
    exact ⟨_, Array.getElem?_push_size, rfl⟩
  have beginOut := (veir_begin_mono "finish" [] _ _ _ trivial begun).1
  obtain ⟨finishOut, openFinish⟩ := veir_resultWire_mono layout calls.length cap _ _ _ openPoint built
  have closeOut := (veir_terminate_mono (.ret refs) _ _ _ openFinish closed).1
  have tailPool := (effectBegin "finish" [] _ _ _ begun).trans
    ((effectResultWire layout calls.length cap _ _ _ built).trans (effectApplied closed (effectTerminate _)))
  exact ⟨before, cut, each.firstLocalSlot.trans prefixExt.firstLocalSlot, memory,
    runtimeEpilogueResumes _ _ _ _ _ _ _ _ begun built closed, beginOut.trans (finishOut.trans closeOut), tailPool⟩

private theorem dispatchMapped {s t : VeIR.Output} {tree : VeIR.Dispatch} {blocks : Blocks}
    (run : (VeIR.emitDispatch "dispatch" tree).run s = .ok ((), t))
    (retains : ∀ b, runtimeDraft b ∈ t.blocks → blocks[b.label]? = some b) :
    ∀ b ∈ tree.blocks "dispatch", blocks[b.label]? = some b := by
  cases Except.ok.inj run
  intro b mem
  apply retains
  apply Array.mem_append.mpr ∘ Or.inr
  apply Array.mem_map.mpr
  exact ⟨b, by simpa using mem, rfl⟩

private theorem accessBlock {body cut setup : VeIR.Output} {layout : MemoryLayout} {cap : Nat} {refs : List Ref}
    {m : VeIRModule} {blocks : Blocks} (before : VeIR.Output)
    (ran : (VeIR.memoryRuntime layout cap).run before = .ok ((), cut)) (tail : OutputExtends cut body)
    (assembled : VeIR.finishModule setup body refs.length = .ok m)
    (header : 0 < setup.blocks.size)
    (map : buildBlockMap m.blocks = .ok blocks) : blocks["access"]? = some (accessEntry layout) := by
  obtain ⟨_, found, _, _, exactBlock⟩ := veir_finish_body_prefix cut setup body m refs.length _
    (accessDraft layout) blocks header tail (memoryRuntime_parts layout cap before cut ran).1 assembled map
  rw [exactBlock _ rfl] at found
  exact found

set_option maxHeartbeats 1600000 in
private theorem buildAccessCertificate {m : VeIRModule} {blocks : Blocks} {layout : MemoryLayout} {cap : Nat}
    {setup body before cut : VeIR.Output}
    (first : VeIR.memoryResultSlot < before.firstLocalSlot)
    (run : (VeIR.memoryRuntime layout cap).run before = .ok ((), cut)) (tailResumes : body.resumes = cut.resumes)
    (nonempty : layout.regions.isEmpty = false)
    (map : buildBlockMap m.blocks = .ok blocks) (global : (m.blocks.toList.flatMap VeIRCore.Block.definitions).Nodup)
    (retains : ∀ (phase : VeIR.Output) (b : VeIRCore.Block), OutputExtends phase cut →
      runtimeDraft b ∈ phase.blocks → blocks[b.label]? = some b)
    (cache : ∀ (phase : VeIR.Output), RuntimeBuilderExtends phase cut → ∀ (key : Nat × UInt64) (ref : Ref),
      phase.constants[key]? = some ref → setup.constants[key]? = some ref)
    (declared : ConstantsDeclared setup) (forms : RuntimeConstantForms setup)
    (accessAt : blocks["access"]? = some (accessEntry layout))
    (trap : VeIRCore.Block) (trapAt : blocks["trap"]? = some trap) (trapArgs : trap.args = []) :
    ∃ code : RuntimeAccessCode setup layout cap blocks body.resumes, code.trap = trap := by
  obtain ⟨entry, regionEnd, loopEnd, eventEnd, offset, firstEq, regions, loop, event, dispatch⟩ :=
    memorySchedule layout cap before cut nonempty run
  have regionPool := emitRegionsExtends layout layout.regions.zipIdx 0 _ _ _ regions
  have loopPool := effectApplied loop effectByteLoop
  have eventPool := effectApplied event (effectEvent cap)
  have loopFirst : loopEnd.firstLocalSlot = before.firstLocalSlot :=
    loopPool.firstLocalSlot.trans (regionPool.firstLocalSlot.trans firstEq)
  obtain ⟨loopCode⟩ := veir_memoryLoop_emitted _ _ loop
  obtain ⟨eventCode⟩ := veir_emitEvent_emitted cap _ _ (loopFirst.symm ▸ first) event
  let tree := VeIR.Dispatch.build eventEnd.resumes 0 eventEnd.resumes.size
  have dispatchPool := effectApplied dispatch (effectDispatch "dispatch" tree)
  have eventOut := (veir_emitDispatch_mono "dispatch" tree _ _ _ trivial dispatch).1
  have loopOut := (veir_emitEvent_mono cap _ _ _ trivial event).1.trans eventOut
  have regionOut := (veir_memoryLoop_mono _ _ _ trivial loop).1.trans loopOut
  have eventRetained := (retains eventEnd · eventOut)
  have eventCached := cache eventEnd dispatchPool
  have sameResumes : body.resumes = eventEnd.resumes :=
    tailResumes.trans (resumeDispatch "dispatch" tree _ _ _ dispatch)
  have dispatchAt := dispatchMapped dispatch (retains cut · (OutputExtends.refl _))
  have rootMem : tree.entryBlock "dispatch" ∈ tree.blocks "dispatch" := by
    rw [VeIR.Dispatch.blocks.eq_def]
    exact List.mem_cons_self
  have targetLabel : (tree.entryBlock "dispatch").label = "dispatch" := by cases tree <;> rfl
  have targetAt : blocks["dispatch"]? = some (tree.entryBlock "dispatch") := by
    simpa only [targetLabel] using dispatchAt _ rootMem
  have targetArgs : (tree.entryBlock "dispatch").args = [] := by cases tree <;> rfl
  obtain ⟨ev, eventAt, resume⟩ := veir_event_certificates eventCode map global eventRetained declared forms eventCached
    trapAt trapArgs targetAt targetArgs
  obtain ⟨bytes⟩ := veir_loop_certificates loopCode map global (retains loopEnd · loopOut) declared forms
    (cache loopEnd (eventPool.trans dispatchPool)) eventAt rfl trapAt trapArgs
  obtain ⟨guards, accepts, chain, resolve, frame⟩ := veir_region_certificates layout setup entry regionEnd offset m blocks
    bytes.load.start trap regions map global (retains regionEnd · regionOut) declared forms
    (cache regionEnd (loopPool.trans (eventPool.trans dispatchPool))) bytes.startAt rfl trapAt trapArgs
  have byteCode : RuntimeAccessBytesCode setup layout blocks ev.event trap :=
    ⟨guards, accepts, bytes.load, bytes.store, chain, resolve, bytes.start, bytes.loadBlocks, bytes.storeBlocks,
      bytes.loadZero, bytes.loadPrepZero, bytes.loadOne, bytes.loadThree, bytes.loadInitOne,
      bytes.storeZero, bytes.storePrepZero, bytes.storeOne, bytes.storeThree, bytes.storeInitOne, frame, bytes.loopFrame, bytes.poolFrame⟩
  have constants (n : String) (w : Width) (v : UInt64) (member : Instruction.bind n (.const w v) ∈ setup.constantDecls.toList) :
      DispatchPreserved tree "dispatch" n := by
    obtain ⟨suffix, _, _, eq⟩ := forms _ member
    apply closedResume
    rw [(Instruction.bind.inj eq).1, nameSecond "%k" suffix 'k' rfl]
    decide
  have pointers (n : String) (h : RuntimePointerName n) : DispatchPreserved tree "dispatch" n :=
    closedResume (pointerNotDispatch h)
  let cert : RuntimeAccessCode setup layout cap blocks eventEnd.resumes :=
    ⟨eventCode.draft.write, trap, ev, byteCode, accessAt, dispatchAt, constants, pointers, resume⟩
  rw [sameResumes]
  exact ⟨cert, rfl⟩

set_option maxHeartbeats 1800000 in
/-- Discharge the access certificate for the exact body and setup runs used
    in successful lowering. An empty layout emits only the direct trap edge. -/
theorem veir_access_code_of_parts (p : Program) (layout : MemoryLayout) (calls : List Invocation) (cap : Nat)
    (refs : List Ref) (body setup : VeIR.Output) (m : VeIRModule) (blocks : Blocks)
    (runtime : (VeIR.runtime p layout calls cap).run
      {firstLocalSlot := VeIR.firstReturnSlot + calls.length, nextSlot := VeIR.firstReturnSlot + calls.length} = .ok (refs, body))
    (header : (VeIR.header layout body.nextSlot cap (if calls.isEmpty then "finish" else "invoke0")).run
      {body with blocks := #[], localValues := {}} = .ok ((), setup))
    (assembled : VeIR.finishModule setup body refs.length = .ok m) (map : buildBlockMap m.blocks = .ok blocks)
    (used : body.resumes.isEmpty = false) :
    ∃ trap, blocks["access"]? = some (accessEntry layout) ∧ blocks["trap"]? = some trap ∧ trap.args = [] ∧
      (layout.regions.isEmpty = false → ∃ code : RuntimeAccessCode setup layout cap blocks body.resumes, code.trap = trap) := by
  obtain ⟨before, cut, first, memory, resumes, tail, tailPool⟩ := accessEpilogue p layout calls cap body refs runtime
  have ran : (VeIR.memoryRuntime layout cap).run before = .ok ((), cut) := by
    cases h : before.resumes.isEmpty with
    | false => simpa only [h, Bool.false_eq_true, ite_false] using memory
    | true =>
      have same : cut = before := by simpa only [h, ite_true] using memory
      rw [resumes, same, h] at used
      cases used
  have headerBuilt := headerNonempty layout body.nextSlot cap _ _ _ header
  have accessAt := accessBlock before ran tail assembled headerBuilt map
  obtain ⟨exit⟩ := veir_exit_code_of_parts p layout calls cap setup body refs m blocks runtime header assembled map
  have trapArgs : exit.trap.args = [] := by rw [exit.trapCode]
  refine ⟨exit.trap, accessAt, exit.trapAt, trapArgs, ?_⟩
  intro nonempty
  obtain ⟨_, _, _, global, _⟩ := veir_finishModule_namespace setup body refs.length m assembled
  have headerPool := veir_header_builder_extends layout body.nextSlot cap _ _ _ header
  have bodyPool := veir_runtime_builder_extends p layout calls cap _ _ _ runtime
  have forms : RuntimeConstantForms setup := headerPool.forms (bodyPool.forms (by intro _ member; simp at member))
  have retains (phase : VeIR.Output) (b : VeIRCore.Block) (ext : OutputExtends phase cut)
      (inPhase : runtimeDraft b ∈ phase.blocks) : blocks[b.label]? = some b := by
    obtain ⟨i, bound, atIndex⟩ := Array.mem_iff_getElem.mp inPhase
    have found := (Array.getElem?_eq_getElem bound).trans (congrArg some atIndex)
    obtain ⟨_, present, _, _, exactBlock⟩ := veir_finish_body_prefix phase setup body m refs.length i _ blocks
      headerBuilt (ext.trans tail) found assembled map
    rw [exactBlock _ rfl] at present
    exact present
  have cache (phase : VeIR.Output) (ext : RuntimeBuilderExtends phase cut) (key : Nat × UInt64) (ref : Ref)
      (h : phase.constants[key]? = some ref) : setup.constants[key]? = some ref :=
    headerPool.cache _ _ (tailPool.cache _ _ (ext.cache _ _ h))
  have reserved : VeIR.memoryResultSlot < before.firstLocalSlot := by
    rw [first]
    simp only [VeIR.firstReturnSlot]
    omega
  exact buildAccessCertificate reserved ran resumes nonempty map global retains cache exit.declared forms accessAt
    exit.trap exit.trapAt trapArgs

/-- State transition contract for a memory edge in an assembled activation.
    The resume block is selected by the lowered continuation table. -/
def RuntimeAccessSteps (setup body : VeIR.Output) (layout : MemoryLayout) (calls cap : Nat)
    (blocks : Blocks) (arity : Nat) (trap : VeIRCore.Block) : Prop :=
  ∀ (st : VeIRCore.State) (mem : Memory) (tr : Array RuntimeEvent) (addr data key inv : UInt64)
    (width : Nat) (endian : Endian) (op : MemOp) (target : String) (dest : VeIRCore.Block),
    0 < width → width ≤ 8 → RuntimeAccessArgs st addr data width endian op key →
    body.resumes[key.toNat]? = some target → blocks[target]? = some dest → dest.args = [] →
    ConstantsLive setup st → RuntimeFixed setup layout body.nextSlot (VeIR.firstReturnSlot + calls) cap st →
    MemoryMatches layout mem st → TraceMatches cap tr st → backingCell st .arena VeIR.invocationSlot = some inv →
    let failure := ∃ fuel next, Steps blocks arity ⟨accessEntry layout, 0, st⟩ fuel ⟨trap, 0, next⟩ ∧
      ConstantsLive setup next ∧ RuntimeFixed setup layout body.nextSlot (VeIR.firstReturnSlot + calls) cap next
    match accessBytes layout mem addr width endian op data with
    | .error _ => failure
    | .ok (bytes, accum) =>
      if tr.size < cap then
        let ev : RuntimeEvent := ⟨inv, op, addr, width, if op == .store then data else accum⟩
        ∃ fuel next, Steps blocks arity ⟨accessEntry layout, 0, st⟩ fuel ⟨dest, 0, next⟩ ∧
          ConstantsLive setup next ∧ RuntimeFixed setup layout body.nextSlot (VeIR.firstReturnSlot + calls) cap next ∧
          MemoryMatches layout bytes next ∧ TraceMatches cap (tr.push ev) next ∧
          backingCell next .arena VeIR.memoryResultSlot = some ev.value ∧
          (∀ i, i ≠ VeIR.traceCountSlot → i ≠ VeIR.memoryResultSlot →
            backingCell next .arena i = backingCell st .arena i) ∧
          ∀ i, backingCell next .localInit i = backingCell st .localInit i
      else failure

set_option maxHeartbeats 1100000 in
/-- The access-step contract follows from successful lowering and the
    assembled block map, whenever the lowered body uses the memory runtime. -/
theorem veir_access_steps_of_lower (p : Program) (layout : MemoryLayout) (calls : List Invocation) (cap : Nat)
    (m : VeIRModule) (blocks : Blocks) (lowered : VeIR.lower p layout calls cap = .ok m)
    (map : buildBlockMap m.blocks = .ok blocks) :
    ∃ (refs : List Ref) (body setup : VeIR.Output),
      (VeIR.runtime p layout calls cap).run
        {firstLocalSlot := VeIR.firstReturnSlot + calls.length, nextSlot := VeIR.firstReturnSlot + calls.length} = .ok (refs, body) ∧
      (VeIR.header layout body.nextSlot cap (if calls.isEmpty then "finish" else "invoke0")).run
        {body with blocks := #[], localValues := {}} = .ok ((), setup) ∧
      (body.resumes.isEmpty = false → ∃ trap, blocks["access"]? = some (accessEntry layout) ∧
        blocks["trap"]? = some trap ∧ RuntimeAccessSteps setup body layout calls.length cap blocks m.returnCount trap) := by
  obtain ⟨refs, body, setup, valid, total, capBound, _, _, _, limit, runtime, header, assembled, _⟩ :=
    veir_lower_parts p layout calls cap m lowered
  refine ⟨refs, body, setup, runtime, header, ?_⟩
  intro used
  obtain ⟨trap, accessAt, trapAt, trapArgs, certificate⟩ :=
    veir_access_code_of_parts p layout calls cap refs body setup m blocks runtime header assembled map used
  refine ⟨trap, accessAt, trapAt, ?_⟩
  intro st mem tr addr data key inv width endian op target dest pos small args index found noArgs live fixed memory trace invAt
  cases empty : layout.regions.isEmpty with
  | false =>
    obtain ⟨code, trapEq⟩ := certificate empty
    have slots := (veir_runtime_builder_extends p layout calls cap _ _ _ runtime).nextSlot
    have room : VeIR.memoryResultSlot < body.nextSlot := by
      change VeIR.firstReturnSlot + calls.length ≤ body.nextSlot at slots
      simp only [VeIR.firstReturnSlot] at slots
      omega
    exact trapEq ▸ veir_access_steps_of_code (arity := m.returnCount) code st mem tr addr data key inv width endian op target dest
      valid total (by omega) limit pos small room args index found noArgs live fixed memory trace invAt
  | true =>
    have noRegions : layout.regions = [] := List.isEmpty_iff.mp empty
    have failed : accessBytes layout mem addr width endian op data = .error s!"out-of-bounds access at {addr} width {width}" := by
      simp [accessBytes, checkAccess, MemoryLayout.contains, noRegions, bind, Except.bind, throw, throwThe]
      rfl
    rw [failed]
    have ran : Steps blocks m.returnCount ⟨accessEntry ⟨[]⟩, 0, st⟩ 1 ⟨trap, 0, st⟩ :=
      veir_access_empty_steps blocks m.returnCount st trap trapAt trapArgs
    exact ⟨1, st, by simpa only [accessEntry, noRegions] using ran, live, fixed⟩

end Silmaril.Proofs.Machine.BNIL.VeIRSound
