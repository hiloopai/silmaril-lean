module

public import Silmaril.Proofs.Machine.BNIL.VeIRRuntime
public import Silmaril.Proofs.Machine.BNIL.VeIRActivationTrial
public import Silmaril.Proofs.Machine.BNIL.VeIRRuntimeAccessLower
import all Silmaril.Proofs.Machine.BNIL.VeIRBuilder
import all Silmaril.Proofs.Machine.BNIL.VeIRCFG
import all Silmaril.Proofs.Machine.BNIL.VeIRRuntimeBuilder
import all Silmaril.Proofs.Machine.BNIL.VeIRRuntimeHeaderLower
import all Silmaril.Proofs.Machine.BNIL.VeIRRuntimeRegionCode
import all Silmaril.Proofs.Machine.BNIL.VeIRRuntimeLoad
import all Silmaril.Proofs.Machine.BNIL.VeIRRuntimeRegions
import all Silmaril.Proofs.Machine.BNIL.VeIRRuntimeBase
import all Silmaril.Proofs.Machine.BNIL.VeIRExpr

public section

namespace Silmaril.Proofs.Machine.BNIL.VeIRSound

open Silmaril.Machine.BNIL VeIRCore

/-- Convert the fixed-state facts across the two proof interfaces. -/
private theorem activationFixed_iff_runtimeFixed (setup : VeIR.Output) (layout : MemoryLayout)
    (slots first capacity : Nat) (st : VeIRCore.State) :
    ActivationFixed setup layout slots first capacity st ↔
      ConstantsLive setup st ∧ RuntimeFixed setup layout slots first capacity st := by
  constructor
  · intro fixed
    obtain ⟨a, present, kind, size, cells⟩ := fixed.arena
    exact ⟨fixed.constants, fixed.arenaBase, ⟨a, present, kind, size, fun i h => ⟨fixed.slotPtrs i h, cells i h⟩⟩,
      fixed.initBase, fixed.localInit, fixed.initPtrs, fixed.traceBase, fixed.trace,
      fixed.byteInitBase, fixed.byteInit, fixed.regions⟩
  · rintro ⟨live, fixed⟩
    obtain ⟨a, present, kind, size, cells⟩ := fixed.arena
    exact ⟨live, fixed.arenaPtr, ⟨a, present, kind, size, fun i h => (cells i h).2⟩,
      fun i h => (cells i h).1, fixed.localInitPtr, fixed.localInit, fixed.localInitSlots,
      fixed.tracePtr, fixed.trace, fixed.byteInitPtr, fixed.byteInit, fixed.regions⟩

private theorem activationMemory_iff_runtimeMemory (layout : MemoryLayout) (mem : Memory) (st : VeIRCore.State) :
    ActivationMemory layout mem st ↔ MemoryMatches layout mem st := Iff.rfl

private def runtimeTraceOf (trace : Array (Nat × MemEvent)) : Array RuntimeEvent :=
  trace.map fun (i, ev) => RuntimeEvent.ofMemEvent i.toUInt64 ev

private theorem activationTrace_iff_runtimeTrace (capacity : Nat) (trace : Array (Nat × MemEvent)) (st : VeIRCore.State) :
    ActivationTrace capacity trace st ↔ TraceMatches capacity (runtimeTraceOf trace) st := by
  constructor
  · rintro ⟨fits, count, events⟩
    refine ⟨by simpa only [runtimeTraceOf, Array.size_map] using fits,
      by simpa only [runtimeTraceOf, Array.size_map] using count, ?_⟩
    intro k hk
    have within : k < trace.size := by simpa only [runtimeTraceOf, Array.size_map] using hk
    let item := trace[k]
    have read : trace[k]? = some item := Array.getElem?_eq_getElem within
    simpa only [runtimeTraceOf, Array.getElem_map, RuntimeEvent.ofMemEvent, RuntimeEvent.header, item] using
      events k item.1 item.2 read
  · rintro ⟨fits, count, events⟩
    refine ⟨by simpa only [runtimeTraceOf, Array.size_map] using fits,
      by simpa only [runtimeTraceOf, Array.size_map] using count, ?_⟩
    intro k i ev found
    obtain ⟨inside, got⟩ := Array.getElem?_eq_some_iff.mp found
    have within : k < (runtimeTraceOf trace).size := by simpa only [runtimeTraceOf, Array.size_map] using inside
    simpa only [runtimeTraceOf, Array.getElem_map, got, RuntimeEvent.ofMemEvent, RuntimeEvent.header] using events k within

private theorem indexedTraceTags_to_runtimeTags {calls : List Invocation} {trace : Array (Nat × MemEvent)}
    {source : Array MemEvent} (tags : IndexedTraceTags calls trace) (same : trace.map Prod.snd = source)
    (limit : calls.length < 2^55) : TraceTags calls (runtimeTraceOf trace) source := by
  have size : source.size = trace.size := by rw [← same, Array.size_map]
  refine ⟨by simpa only [runtimeTraceOf, Array.size_map] using size, ?_⟩
  intro k hk
  have inside : k < trace.size := size ▸ hk
  let item := trace[k]
  have read : trace[k]? = some item := Array.getElem?_eq_getElem inside
  obtain ⟨call, listed, tag, pos, width⟩ := tags k item.1 item.2 read
  have idxBound := Nat.lt_trans (List.getElem?_eq_some_iff.mp listed).1 limit
  have projected : (runtimeTraceOf trace)[k]! = RuntimeEvent.ofMemEvent item.1.toUInt64 item.2 := by
    rw [getElem!_pos (runtimeTraceOf trace) k (by simpa only [runtimeTraceOf, Array.size_map] using inside)]
    simp only [runtimeTraceOf, Array.getElem_map, item]
  have sourceAt : source[k]? = some item.2 := by
    rw [← same, Array.getElem?_map, read]
    rfl
  have srcItem := Option.some.inj ((Array.getElem?_eq_getElem hk).symm.trans sourceAt)
  have physical : (runtimeTraceOf trace)[k]!.invocation.toNat = item.1 := by
    rw [projected]
    exact veir_toNat_of_lt (by omega)
  refine ⟨call, ?_, physical ▸ idxBound, srcItem ▸ pos, srcItem ▸ width, srcItem ▸ tag, ?_⟩
  · rw [physical, ← Array.getElem?_toList, List.toList_toArray]
    exact listed
  · rw [projected, srcItem]
    rfl

private theorem headerBoundary {calls : List Invocation} {blocks : Blocks} {setup : VeIR.Output}
    {layout : MemoryLayout} {slots first capacity : Nat} {st : VeIRCore.State} {start : VeIRCore.Block}
    (mapped : blocks[if calls.isEmpty then "finish" else "invoke0"]? = some start)
    (live : ConstantsLive setup st) (fixed : RuntimeFixed setup layout slots first capacity st)
    (memory : MemoryMatches layout {} st) (trace : TraceMatches capacity #[] st)
    (flag : backingCell st .arena VeIR.trapSlot = some 0) :
    InvocationsAt calls blocks setup layout slots first capacity 0 calls ⟨#[], {}⟩ ⟨start, 0, st⟩ := by
  apply InvocationsAt.startEmpty mapped rfl
    ((activationFixed_iff_runtimeFixed _ _ _ _ _ _).2 ⟨live, fixed⟩) ((activationMemory_iff_runtimeMemory _ _ _).2 memory)
  · apply (activationTrace_iff_runtimeTrace _ _ _).2
    simpa only [runtimeTraceOf, Array.map_empty] using trace
  · exact flag

private theorem finishBoundary {calls : List Invocation} {setup : VeIR.Output} {blocks : Blocks}
    {layout : MemoryLayout} {slots first capacity arity : Nat} {src : RunResult} {out : VeIRCore.Frame}
    (boundary : InvocationsAt calls blocks setup layout slots first capacity calls.length [] src out)
    (code : RuntimeFinishCode layout calls.length capacity first setup out.block arity)
    (reserved : VeIR.firstReturnSlot + calls.length ≤ first) (allocated : first ≤ slots)
    (layoutBound : layout.totalSize < 2^63) (traceBound : capacity * 3 < 2^63) (callsFit : calls.length < 2^55) :
    ∃ next wire, Steps blocks arity out out.block.body.size ⟨out.block, out.block.body.size, next⟩ ∧
      step blocks arity ⟨out.block, out.block.body.size, next⟩ = .ok (.done wire) ∧
      decodeWire layout calls capacity wire = .ok (false, src.returns, expectedSnapshot layout src.state.memory, src.state.trace) := by
  obtain ⟨live, fixed⟩ := (activationFixed_iff_runtimeFixed _ _ _ _ _ _).1 boundary.fixed
  obtain ⟨trace, same, packed, tags⟩ := boundary.trace
  obtain ⟨next, wire, ran, terminal, _, decoded⟩ := veir_finish_steps_of_code layout calls capacity slots first setup blocks
    out.block arity out.state src.state.memory src.returns (runtimeTraceOf trace) src.state.trace code live fixed reserved
    allocated layoutBound traceBound boundary.trapClear boundary.count boundary.returnCells boundary.memory
    ((activationTrace_iff_runtimeTrace _ _ _).1 packed) (indexedTraceTags_to_runtimeTags tags same callsFit)
  have atZero : VeIRCore.Frame.mk out.block 0 out.state = out := by cases out; cases boundary.start; rfl
  exact ⟨next, wire, atZero ▸ ran, terminal, decoded⟩

private theorem trapBoundary {setup : VeIR.Output} {blocks : Blocks} {layout : MemoryLayout} {finish : VeIRCore.Block}
    {count capacity slots first arity : Nat} {one : Ref} {out : VeIRCore.Frame}
    (boundary : ActivationTrap blocks setup layout slots first capacity out)
    (shape : out.block = ⟨"trap", [], #[.store .i64 one (VeIR.ptrRef s!"%slot{VeIR.trapSlot}")], .br ⟨"finish", []⟩⟩)
    (code : RuntimeFinishCode layout count capacity first setup finish arity)
    (declared : ConstantsDeclared setup) (cached : setup.constants[(64, (1 : UInt64))]? = some one)
    (reserved : VeIR.firstReturnSlot + count ≤ first) (allocated : first ≤ slots)
    (layoutBound : layout.totalSize < 2^63) (traceBound : capacity * 3 < 2^63)
    (mapped : blocks["finish"]? = some finish) (args : finish.args = []) :
    ∃ next wire, Steps blocks arity out (2 + finish.body.size) ⟨finish, finish.body.size, next⟩ ∧
      step blocks arity ⟨finish, finish.body.size, next⟩ = .ok (.done wire) ∧ wire[0]? = some 1 := by
  obtain ⟨live, fixed⟩ := (activationFixed_iff_runtimeFixed _ _ _ _ _ _).1 boundary.2
  obtain ⟨next, wire, ran, terminal, flag⟩ := veir_trap_steps_of_code layout count capacity slots first setup blocks finish arity
    out.state one code live fixed declared cached reserved allocated layoutBound traceBound mapped args
  have atTrap : VeIRCore.Frame.mk ⟨"trap", [], #[.store .i64 one (VeIR.ptrRef s!"%slot{VeIR.trapSlot}")], .br ⟨"finish", []⟩⟩
      0 out.state = out := by rw [← shape, ← boundary.1.2]
  exact ⟨next, wire, atTrap ▸ ran, terminal, flag⟩

private theorem slotName_kind (i : Nat) (tag : String) (s : tag.toList[1]? = some 's')
    (l : tag.toList[2]? = some 'l') : ExprNameBefore (tag ++ toString i) 0 := by
  intro n _
  constructor <;> intro eq
  · have different := congrArg (fun key : String => key.toList[1]?) eq
    change (tag ++ toString i).toList[1]? = ("%v" ++ toString n).toList[1]? at different
    rw [nameSecond tag _ _ s, nameSecond "%v" (toString n) 'v' rfl] at different
    cases different
  · have third (pref suffix : String) (c : Char) (found : pref.toList[2]? = some c) :
        (pref ++ suffix).toList[2]? = some c := by
      rw [String.toList_append, List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).1]
      exact found
    have different := congrArg (fun key : String => key.toList[2]?) eq
    change (tag ++ toString i).toList[2]? = ("%selected" ++ toString n).toList[2]? at different
    rw [third tag _ _ l, third "%selected" (toString n) 'e' rfl] at different
    cases different

private theorem fixedExprNames {setup : VeIR.Output} {layout : MemoryLayout} {slots first : Nat}
    (forms : RuntimeConstantForms setup) (name : String) (h : RuntimeName setup layout slots first name) :
    ExprNameBefore name 0 ∧ name.toList[1]? ≠ some 'v' := by
  rcases h with fixed | ⟨i, _, rfl⟩ | ⟨i, _, _, rfl⟩ | ⟨i, _, eq⟩ | ⟨w, v, known⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at fixed
    rcases fixed with rfl | rfl | rfl | rfl <;> exact ⟨ExprNameBefore.ofKind (by decide) (by decide) _, by decide⟩
  · exact ⟨slotName_kind i "%slot" rfl rfl, by
      change ("%slot" ++ toString i).toList[1]? ≠ some 'v'
      rw [nameSecond "%slot" _ 's' rfl]; decide⟩
  · exact ⟨slotName_kind i "%slot_init" rfl rfl, by
      change ("%slot_init" ++ toString i).toList[1]? ≠ some 'v'
      rw [nameSecond "%slot_init" _ 's' rfl]; decide⟩
  · rw [eq]
    change ExprNameBefore ("%r" ++ toString i) 0 ∧ ("%r" ++ toString i).toList[1]? ≠ some 'v'
    have h : ("%r" ++ toString i).toList[1]? = some 'r' := nameSecond "%r" _ 'r' rfl
    exact ⟨ExprNameBefore.ofKind (by rw [h]; intro impossible; cases impossible) (by rw [h]; intro impossible; cases impossible) _, by rw [h]; intro impossible; cases impossible⟩
  · obtain ⟨suffix, _, _, eq⟩ := forms _ known
    rw [(Instruction.bind.inj eq).1]
    have h : ("%k" ++ suffix).toList[1]? = some 'k' := nameSecond "%k" _ 'k' rfl
    exact ⟨ExprNameBefore.ofKind (by rw [h]; intro impossible; cases impossible) (by rw [h]; intro impossible; cases impossible) _, by rw [h]; intro impossible; cases impossible⟩

private theorem headerDefinesRuntime {setup : VeIR.Output} {layout : MemoryLayout} {slots first cap : Nat}
    {entry : VeIRCore.Block} {clear : ClearCode}
    (header : RuntimeHeaderCode setup layout slots first cap entry clear) (noArgs : entry.args = [])
    (name : String) (h : RuntimeName setup layout slots first name) : name ∈ entry.definitions := by
  obtain ⟨actions, format, _, plan, _⟩ := header.prefixPlan
  rw [headerEntryDefinitions setup actions slots clear.zero entry noArgs format]
  have hasPointer {key : String} {p : Pointer} (member : EntryHasPointer actions key p) :
      key ∈ (actions.map EntryAction.instruction).flatMap instructionDefinitions := by
    obtain ⟨act, present, assigned⟩ := member
    exact List.mem_flatMap.mpr ⟨act.instruction, List.mem_map_of_mem present, entryDefines assigned⟩
  apply List.mem_append.mpr
  rcases h with fixed | ⟨i, bound, rfl⟩ | ⟨i, lower, upper, rfl⟩ | ⟨i, bound, rfl⟩ | ⟨w, v, known⟩
  · right
    simp only [List.mem_cons, List.not_mem_nil, or_false] at fixed
    rcases fixed with rfl | rfl | rfl | rfl
    · exact hasPointer plan.arenaPtr
    · exact hasPointer plan.localInitPtr
    · exact hasPointer plan.tracePtr
    · exact hasPointer plan.byteInitPtr
  · exact .inr (hasPointer (plan.slotPtrs i bound))
  · exact .inr (hasPointer (plan.localSlots i lower upper))
  · exact .inr (hasPointer (plan.regions i layout.regions[i] (List.getElem?_eq_getElem bound)).1)
  · exact .inl (List.mem_flatMap.mpr ⟨_, known, by simp [instructionDefinitions]⟩)

private theorem checkedModule {setup body : VeIR.Output} {n : Nat} {m : VeIRModule}
    (assembled : VeIR.finishModule setup body n = .ok m) : ∃ seen, checkDefinitions m.blocks = .ok seen := by
  unfold VeIR.finishModule at assembled
  obtain ⟨source, _, rest⟩ := veir_except_bind_ok assembled
  obtain ⟨_, _, rest⟩ := veir_except_bind_ok rest
  obtain ⟨seen, checked, final⟩ := veir_except_bind_ok rest
  change Except.ok (⟨source, n⟩ : VeIRModule) = .ok m at final
  cases Except.ok.inj final
  exact ⟨seen, checked⟩

private theorem accessInputs_keep (request : AccessRequest) (resume : Nat) (s : VeIRCore.State) (key : String)
    (protectedName : key ∉ accessInputNames) : ((request.words resume).install s).values[key]? = s.values[key]? := by
  simp only [accessInputNames, List.mem_cons, List.not_mem_nil, or_false, not_or] at protectedName
  obtain ⟨a, d, w, l, op, r⟩ := protectedName
  simp only [AccessWords.install, Std.HashMap.getElem?_insert, beq_iff_eq, Ne.symm a, Ne.symm d, Ne.symm w, Ne.symm l, Ne.symm op, Ne.symm r, ite_false]

private theorem accessInputs_second {name : String} {c : Char} (h : name.toList[1]? = some c)
    (a : c ≠ 'a') (d : c ≠ 'd') (w : c ≠ 'w') (l : c ≠ 'l') (o : c ≠ 'o') (r : c ≠ 'r') :
    name ∉ accessInputNames := by
  intro hit
  simp only [accessInputNames, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl | rfl | rfl
  · exact a (Option.some.inj h.symm)
  · exact d (Option.some.inj h.symm)
  · exact w (Option.some.inj h.symm)
  · exact l (Option.some.inj h.symm)
  · exact o (Option.some.inj h.symm)
  · exact r (Option.some.inj h.symm)

private theorem accessInputs_pointer {name : String} (h : RuntimePointerName name) : name ∉ accessInputNames := by
  rcases h with known | ⟨i, rfl | rfl | rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at known
    rcases known with rfl | rfl | rfl | rfl <;> decide
  · exact accessInputs_second (nameSecond "%slot" (toString i) 's' rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact accessInputs_second (nameSecond "%slot_init" (toString i) 's' rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro hit
    simp only [accessInputNames, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with eq | eq | eq | eq | eq | eq
    · exact differentSecond (nameSecond "%r" (toString i) 'r' rfl) (by rfl) (by decide) eq
    · exact differentSecond (nameSecond "%r" (toString i) 'r' rfl) (by rfl) (by decide) eq
    · exact differentSecond (nameSecond "%r" (toString i) 'r' rfl) (by rfl) (by decide) eq
    · exact differentSecond (nameSecond "%r" (toString i) 'r' rfl) (by rfl) (by decide) eq
    · exact differentSecond (nameSecond "%r" (toString i) 'r' rfl) (by rfl) (by decide) eq
    · have length := congrArg (fun s : String => s.toList[2]?) eq
      have suffix (n : Nat) : ("%r" ++ toString n).toList[2]? = (toString n).toList[0]? := by
        rw [String.toList_append, List.getElem?_append_right (by decide)]
        rfl
      rw [show s!"%r{i}" = "%r" ++ toString i by rfl, suffix] at length
      exact numeric_repr_not_e i length

private theorem accessInstalled {setup : VeIR.Output} {layout : MemoryLayout} {slots first cap : Nat}
    (forms : RuntimeConstantForms setup) (request : AccessRequest) (resume : Nat) (s : VeIRCore.State)
    (ready : ActivationFixed setup layout slots first cap s) :
    ConstantsLive setup ((request.words resume).install s) ∧
      RuntimeFixed setup layout slots first cap ((request.words resume).install s) := by
  obtain ⟨live, fixed⟩ := (activationFixed_iff_runtimeFixed _ _ _ _ _ _).1 ready
  refine ⟨?_, runtime_fixed_values fixed (fun key known => accessInputs_keep request resume s key (accessInputs_pointer known)) rfl⟩
  intro name w v declared
  obtain ⟨tail, _, _, eq⟩ := forms _ declared
  have safe : name ∉ accessInputNames := by
    rw [(Instruction.bind.inj eq).1]
    exact accessInputs_second (nameSecond "%k" tail 'k' rfl) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  simp only [VeIRCore.State.integer, VeIRCore.State.lookup, accessInputs_keep _ _ _ _ safe] at *
  exact live name w v declared

private def AccessRequest.operation (request : AccessRequest) : MemOp :=
  if request.payload.isSome then .store else .load

private theorem accessArguments_installed (request : AccessRequest) (resume : Nat) (s : VeIRCore.State) :
    RuntimeAccessArgs ((request.words resume).install s) request.address (request.payload.getD 0)
      request.width request.endian request.operation resume.toUInt64 := by
  constructor <;> apply veir_integer_of_value rfl <;>
    simp (config := {decide := true}) only [AccessRequest.words, AccessWords.install, VeIR.intRef,
      Std.HashMap.getElem?_insert, ite_false, ite_true, Option.some.injEq, truth]
  cases payload : request.payload <;> simp [AccessRequest.operation, payload, MemOp.code]

private def AccessRequest.resultWord (request : AccessRequest) (accum : UInt64) : UInt64 :=
  if request.operation == .store then request.payload.getD 0 else accum

private def AccessRequest.event (request : AccessRequest) (tag accum : UInt64) : MemEvent :=
  ⟨tag, request.operation, request.address, request.width, request.resultWord accum⟩

private theorem accessEffect (request : AccessRequest) (layout : MemoryLayout) (tag : UInt64) (src : Silmaril.Machine.BNIL.State) :
    request.effect layout tag src =
      (accessBytes layout src.memory request.address request.width request.endian request.operation (request.payload.getD 0)).map
        (fun (bytes, accum) => (request.resultWord accum, ⟨bytes, src.trace.push (request.event tag accum)⟩)) := by
  cases checked : checkAccess layout request.address request.width with
  | error => simp [AccessRequest.effect, accessBytes, checked, bind, Except.bind, Except.map]
  | ok _ =>
    cases payload : request.payload with
    | none =>
      cases loaded : loadBytes src.memory request.address request.width request.endian <;>
        simp (config := {decide := true}) [AccessRequest.effect, accessBytes, checked, payload, loaded, AccessRequest.operation,
          AccessRequest.event, AccessRequest.resultWord, bind, Except.bind, pure, Except.pure, Except.map]
    | some _ =>
      simp (config := {decide := true}) [AccessRequest.effect, accessBytes, checked, payload, AccessRequest.operation,
        AccessRequest.event, AccessRequest.resultWord, bind, Except.bind, pure, Except.pure, Except.map]

private theorem accessTrace_push (trace : Array (Nat × MemEvent)) (inv : Nat) (event : MemEvent) :
    runtimeTraceOf (trace.push (inv, event)) = (runtimeTraceOf trace).push (RuntimeEvent.ofMemEvent inv.toUInt64 event) := by
  simp [runtimeTraceOf, Array.map_push]

set_option maxHeartbeats 1200000 in
private theorem accessRuntime_of_steps {setup body : VeIR.Output} {layout : MemoryLayout}
    {calls cap arity : Nat} {blocks : Blocks} {trap : VeIRCore.Block}
    (resumeBound : body.resumes.size < 2^64) (forms : RuntimeConstantForms setup)
    (mapped : blocks["access"]? = some (accessEntry layout)) (trapAt : blocks["trap"]? = some trap)
    (runtime : RuntimeAccessSteps setup body layout calls cap blocks arity trap) :
    AccessRuntime blocks setup layout arity body.nextSlot (VeIR.firstReturnSlot + calls) cap body.resumes (accessEntry layout) := by
  constructor
  · exact mapped
  · rfl
  · intro invocations request resume label join invocation tag src next before word history pos small index found noArgs
      ready matching traceEq trace ran fits
    let s := (request.words resume).install before
    have resumeWord : resume.toUInt64.toNat = resume := veir_toNat_of_lt
      (Nat.lt_trans (Array.getElem?_eq_some_iff.mp index).1 resumeBound)
    obtain ⟨live, fixed⟩ := accessInstalled forms request resume before ready
    have walked := runtime s src.memory (runtimeTraceOf history) request.address (request.payload.getD 0)
      resume.toUInt64 invocation.toUInt64 request.width request.endian request.operation label join pos small
      (accessArguments_installed request resume before) (resumeWord.symm ▸ index) found noArgs live fixed
      matching.memory ((activationTrace_iff_runtimeTrace _ _ _).1 trace) matching.invocationSlot
    rw [accessEffect] at ran
    cases result : accessBytes layout src.memory request.address request.width request.endian request.operation (request.payload.getD 0) with
    | error => simp [result, Except.map] at ran
    | ok pair =>
      obtain ⟨bytes, accum⟩ := pair
      rw [result] at ran walked
      change Except.ok (request.resultWord accum, ⟨bytes, src.trace.push (request.event tag accum)⟩) = .ok (word, next) at ran
      cases Except.ok.inj ran
      have traceFit : (runtimeTraceOf history).size < cap := by
        have size := congrArg Array.size traceEq
        simp only [runtimeTraceOf, Array.size_map, Array.size_push] at fits size ⊢
        omega
      simp only [traceFit, ite_true] at walked
      obtain ⟨fuel, after, steps, nowLive, nowFixed, mem, saved, ret, arena, init⟩ := walked
      refine ⟨fuel, after, steps, (activationFixed_iff_runtimeFixed _ _ _ _ _ _).2 ⟨nowLive, nowFixed⟩,
        mem, ?_, ⟨request.event tag accum, rfl, ?_⟩, ⟨arena, init⟩, ret⟩
      · exact (arena _ (by decide) (by decide)).trans matching.invocationSlot
      · apply (activationTrace_iff_runtimeTrace _ _ _).2
        rw [accessTrace_push]
        exact saved
  · intro invocations request resume label join invocation tag src before pos small index found noArgs ready matching failure
    let s := (request.words resume).install before
    have resumeWord : resume.toUInt64.toNat = resume := veir_toNat_of_lt
      (Nat.lt_trans (Array.getElem?_eq_some_iff.mp index).1 resumeBound)
    obtain ⟨history, traceEq, trace, _⟩ := matching.trace
    obtain ⟨live, fixed⟩ := accessInstalled forms request resume before ready
    have walked := runtime s src.memory (runtimeTraceOf history) request.address (request.payload.getD 0)
      resume.toUInt64 invocation.toUInt64 request.width request.endian request.operation label join pos small
      (accessArguments_installed request resume before) (resumeWord.symm ▸ index) found noArgs live fixed
      matching.memory ((activationTrace_iff_runtimeTrace _ _ _).1 trace) matching.invocationSlot
    have conclude (h : ∃ fuel next, Steps blocks arity ⟨accessEntry layout, 0, s⟩ fuel ⟨trap, 0, next⟩ ∧
        ConstantsLive setup next ∧ RuntimeFixed setup layout body.nextSlot (VeIR.firstReturnSlot + calls) cap next) :
        ∃ fuel next, Steps blocks arity ⟨accessEntry layout, 0, s⟩ fuel next ∧
          ActivationTrap blocks setup layout body.nextSlot (VeIR.firstReturnSlot + calls) cap next := by
      obtain ⟨fuel, next, steps, nowLive, nowFixed⟩ := h
      exact ⟨fuel, ⟨trap, 0, next⟩, steps, ⟨trapAt, rfl⟩, (activationFixed_iff_runtimeFixed _ _ _ _ _ _).2 ⟨nowLive, nowFixed⟩⟩
    rw [accessEffect] at failure
    cases result : accessBytes layout src.memory request.address request.width request.endian request.operation (request.payload.getD 0) with
    | error => rw [result] at walked; exact conclude walked
    | ok pair =>
      obtain ⟨bytes, accum⟩ := pair
      rw [result] at walked failure
      have size := congrArg Array.size traceEq
      have overflow : cap < src.trace.size + 1 := by simpa only [Except.map, Array.size_push] using failure
      have full : ¬ (runtimeTraceOf history).size < cap := by
        simp only [runtimeTraceOf, Array.size_map] at size ⊢
        omega
      exact conclude (by simpa only [full, ite_false] using walked)


set_option maxHeartbeats 1800000 in
/-- Successful lowering simulates a run up to completion or a semantic trap,
    including a trap on the first event beyond the target's trace capacity. -/
theorem veir_lower_sound (p : Program) (layout : MemoryLayout) (calls : List Invocation)
    (capacity : Nat) (m : VeIRModule) (sourceFuel : Nat)
    (lowered : VeIR.lower p layout calls capacity = .ok m)
    (nonBudget : runInvocations p layout calls {} sourceFuel ≠ .error "instruction budget exhausted") :
    ∃ fuel wire, exec m fuel = .ok wire ∧
      match runInvocations p layout calls {} sourceFuel with
      | .ok result => if result.state.trace.size ≤ capacity then
          decodeWire layout calls capacity wire = .ok (false, result.returns,
            expectedSnapshot layout result.state.memory, result.state.trace)
        else wire[0]? = some 1
      | .error _ => wire[0]? = some 1 := by
  obtain ⟨refs, body, setup, valid, layoutBound, traceBound, callsFit, validated, slotsFit, resumesFit,
    runtime, header, assembled, arity⟩ := veir_lower_parts p layout calls capacity m lowered
  obtain ⟨blocks, mapped, _, _, _⟩ := veir_finishModule_namespace setup body refs.length m assembled
  obtain ⟨exit⟩ := veir_exit_code_of_parts p layout calls capacity setup body refs m blocks runtime header assembled mapped
  let first := VeIR.firstReturnSlot + calls.length
  have bodyPool := veir_runtime_builder_extends p layout calls capacity _ _ _ runtime
  have headerPool := veir_header_builder_extends layout body.nextSlot capacity _ _ _ header
  have forms : RuntimeConstantForms setup := headerPool.forms (bodyPool.forms (by intro _ h; simp at h))
  have allocated : first ≤ body.nextSlot := bodyPool.nextSlot
  have trapArgs : exit.trap.args = [] := by rw [exit.trapCode]
  have shape : BodyAssembly setup body m blocks :=
    ⟨headerNonempty _ _ _ _ _ _ header, arity.symm ▸ assembled, mapped⟩
  have env : ExprEnvironment blocks setup body m layout body.nextSlot first capacity exit.trap :=
    ⟨shape, headerPool.decls, fun name h => (fixedExprNames forms name h).1,
      fun name h => (fixedExprNames forms name h).2, exit.trapAt, trapArgs⟩
  obtain ⟨entryCode, clear, codeAt, _, label, entryArgs, _, _, _, headerCode⟩ :=
    headerCode_of_parts p layout calls capacity m blocks refs body setup slotsFit layoutBound traceBound
      runtime header assembled mapped lowered
  obtain ⟨seen, checked⟩ := checkedModule assembled
  let phi : PhiEnvironment setup layout body.nextSlot first m :=
    ⟨seen, checked, entryCode, codeAt, label, headerDefinesRuntime headerCode entryArgs⟩
  have access : AccessRuntimeAvailable blocks setup layout m.returnCount body.nextSlot first capacity body.resumes := by
    intro used
    obtain ⟨ar, ab, ah, actual, actualHeader, accessSteps⟩ := veir_access_steps_of_lower p layout calls capacity m blocks lowered mapped
    obtain ⟨sameRefs, sameBody⟩ := Prod.mk.inj (Except.ok.inj (actual.symm.trans runtime))
    subst ar
    subst ab
    have sameSetup := (Prod.mk.inj (Except.ok.inj (actualHeader.symm.trans header))).2
    subst ah
    have nonempty : body.resumes.isEmpty = false := by
      cases empty : body.resumes.isEmpty
      · rfl
      · have zero : body.resumes.size = 0 := Array.isEmpty_iff_size_eq_zero.mp empty
        omega
    obtain ⟨trap, accAt, trapAt, stepAccess⟩ := accessSteps nonempty
    exact ⟨_, accessRuntime_of_steps resumesFit forms accAt trapAt stepAccess⟩
  obtain ⟨hs, hb, entry, start, _, initState, ⟨hr, actual, actualHeader, _⟩, atZero, atEntry, atStart, _,
    init, live, fixed, mem, trace, flag, _⟩ := veir_header_steps_of_lower p layout calls capacity m blocks lowered mapped
  obtain ⟨sameRefs, sameBody⟩ := Prod.mk.inj (Except.ok.inj (actual.symm.trans runtime))
  subst hr
  subst hb
  have sameSetup := (Prod.mk.inj (Except.ok.inj (actualHeader.symm.trans header))).2
  subst hs
  have sameEntry : entry = entryCode := Option.some.inj (atZero.symm.trans codeAt)
  subst entryCode
  have enter := transfer_empty blocks ({} : VeIRCore.State) entry.label entry (by rw [label]; exact atEntry) entryArgs
  have ready := headerBoundary (calls := calls) atStart live fixed mem trace flag
  obtain ⟨_, out, invoked, reached⟩ := veir_runtime_invocations_steps calls refs env valid validated
    (Nat.le_refl _) runtime phi access {} ⟨start, 0, initState⟩ ready nonBudget
  have ran := init.trans invoked
  have countBound : capacity * 3 < 2^63 := by omega
  have finishCode : RuntimeFinishCode layout calls.length capacity first setup exit.finish m.returnCount :=
    arity.symm ▸ exit.finishCode
  have atTrap (stopped : ActivationTrap blocks setup layout body.nextSlot first capacity out) :
      ∃ fuel wire, exec m fuel = .ok wire ∧ wire[0]? = some 1 := by
    have same : out.block = exit.trap := Option.some.inj (stopped.1.1.symm.trans exit.trapAt)
    obtain ⟨_, wire, steps, terminal, trapped⟩ := trapBoundary stopped (same.trans exit.trapCode)
      finishCode exit.declared exit.oneCached (Nat.le_refl _) allocated layoutBound countBound exit.finishAt exit.finishArgs
    exact ⟨_, wire, veir_exec_of_steps _ _ _ _ _ _ wire mapped atZero enter (ran.trans steps) terminal, trapped⟩
  cases ranSource : runInvocations p layout calls {} sourceFuel with
  | error _ => rw [ranSource] at reached; exact atTrap reached
  | ok result =>
    rw [ranSource] at reached
    by_cases fits : result.state.trace.size ≤ capacity
    · simp only [ite_eq_left fits] at reached ⊢
      have got : blocks["finish"]? = some out.block := reached.position
      have same : out.block = exit.finish := Option.some.inj (got.symm.trans exit.finishAt)
      obtain ⟨_, wire, steps, terminal, decoded⟩ := finishBoundary reached (same.symm ▸ finishCode)
        (Nat.le_refl _) allocated layoutBound countBound callsFit
      exact ⟨_, wire, veir_exec_of_steps _ _ _ _ _ _ wire mapped atZero enter (ran.trans steps) terminal, decoded⟩
    · simp only [ite_eq_right fits] at reached ⊢
      exact atTrap reached

/-- When the successful source trace fits, the target returns the exact
    source return values, memory snapshot, and ordered tagged events. -/
theorem veir_lower_sound_ok {p : Program} {layout : MemoryLayout} {calls : List Invocation}
    {capacity : Nat} {m : VeIRModule} {sourceFuel : Nat} {result : RunResult}
    (lowered : VeIR.lower p layout calls capacity = .ok m)
    (source : runInvocations p layout calls {} sourceFuel = .ok result)
    (fits : result.state.trace.size ≤ capacity) :
    ∃ fuel wire, exec m fuel = .ok wire ∧
      decodeWire layout calls capacity wire = .ok (false, result.returns,
        expectedSnapshot layout result.state.memory, result.state.trace) := by
  have budget : runInvocations p layout calls {} sourceFuel ≠ .error "instruction budget exhausted" := by
    rw [source]; intro h; cases h
  simpa only [source, fits, ite_true] using veir_lower_sound p layout calls capacity m sourceFuel lowered budget

/-- A semantic source error or a successful trace that exceeds target
    capacity yields the application trap wire. Source fuel exhaustion is
    outside the statement. -/
theorem veir_lower_sound_trap {p : Program} {layout : MemoryLayout} {calls : List Invocation}
    {capacity : Nat} {m : VeIRModule} {sourceFuel : Nat}
    (lowered : VeIR.lower p layout calls capacity = .ok m)
    (trapped : match runInvocations p layout calls {} sourceFuel with
      | .error message => message ≠ "instruction budget exhausted"
      | .ok result => capacity < result.state.trace.size) :
    ∃ fuel wire, exec m fuel = .ok wire ∧ wire[0]? = some 1 := by
  cases h : runInvocations p layout calls {} sourceFuel with
  | error message =>
    rw [h] at trapped
    have budget : runInvocations p layout calls {} sourceFuel ≠ .error "instruction budget exhausted" := by
      rw [h]; exact fun eq => trapped (Except.error.inj eq)
    simpa only [h] using veir_lower_sound p layout calls capacity m sourceFuel lowered budget
  | ok result =>
    rw [h] at trapped
    have budget : runInvocations p layout calls {} sourceFuel ≠ .error "instruction budget exhausted" := by
      rw [h]; intro impossible; cases impossible
    simpa only [h, Nat.not_le_of_lt trapped, ite_false] using veir_lower_sound p layout calls capacity m sourceFuel lowered budget

end Silmaril.Proofs.Machine.BNIL.VeIRSound
