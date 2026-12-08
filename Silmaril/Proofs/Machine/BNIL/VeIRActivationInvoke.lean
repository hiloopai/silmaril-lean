module

public import Silmaril.Proofs.Machine.BNIL.VeIRActivationSound
import all Silmaril.Proofs.Machine.BNIL.VeIRActivationTransitions
import all Silmaril.Proofs.Machine.BNIL.VeIRActivationLowering
import all Silmaril.Proofs.Machine.BNIL.VeIRExpr
import all Silmaril.Proofs.Machine.BNIL.VeIRBuilder

public section

namespace Silmaril.Proofs.Machine.BNIL.VeIRSound

open Silmaril.Machine.BNIL VeIRCore

private theorem invokeConstantRead (setup s t : VeIR.Output) (blocks : Blocks) (frame : VeIRCore.Frame)
    (word : UInt64) (ref : Ref) (point : AtPoint blocks s frame) (pool : ConstantsDeclared s)
    (prefixConstants : t.constantDecls.toList <+: setup.constantDecls.toList) (live : ConstantsLive setup frame.state)
    (emitted : (VeIR.constant word).run s = .ok (ref, t)) :
    AtPoint blocks t frame ∧ frame.state.integer w64 ref = .ok word := by
  obtain ⟨landed, read⟩ := veir_constant_at_point blocks s t setup frame w64 word ref point pool prefixConstants live emitted
  simp only [veir_mask_small w64 word (UInt64.toNat_lt word)] at read
  exact ⟨landed, read⟩

private theorem invokeConstantsRead (setup s t : VeIR.Output) (blocks : Blocks) (frame : VeIRCore.Frame)
    (words : List UInt64) (refs : List Ref) (point : AtPoint blocks s frame) (opened : OpenPoint s)
    (pool : ConstantsDeclared s) (prefixConstants : t.constantDecls.toList <+: setup.constantDecls.toList)
    (live : ConstantsLive setup frame.state) (emitted : (words.mapM (VeIR.constant ·)).run s = .ok (refs, t)) :
    AtPoint blocks t frame ∧ refs.mapM (frame.state.integer w64) = .ok words := by
  induction words generalizing s t refs with
  | nil =>
    change Except.ok ([], s) = .ok (refs, t) at emitted
    cases Except.ok.inj emitted
    exact ⟨point, rfl⟩
  | cons word words ih =>
    rw [List.mapM_cons, StateT.run_bind] at emitted
    obtain ⟨⟨ref, mid⟩, headEmit, tailEmit⟩ := veir_except_bind_ok emitted
    rw [StateT.run_bind] at tailEmit
    obtain ⟨⟨tailRefs, last⟩, tailRun, result⟩ := veir_except_bind_ok tailEmit
    change Except.ok (ref :: tailRefs, last) = .ok (refs, t) at result
    cases Except.ok.inj result
    obtain ⟨headExt, headOpen⟩ := fConst 0 word 64 s ref mid (Nat.zero_le _) ⟨Nat.zero_le _, opened⟩ headEmit
    obtain ⟨tailExt, _⟩ := fListMapM 0 words _ (fun v => fConst 0 v 64) mid tailRefs t (Nat.zero_le _) headOpen tailRun
    obtain ⟨midpoint, read⟩ := invokeConstantRead setup s mid blocks frame word ref point pool
      (tailExt.output.constants.trans prefixConstants) live headEmit
    obtain ⟨endPoint, tailRead⟩ := ih mid t tailRefs midpoint headOpen.2 (headExt.declared pool) prefixConstants tailRun
    exact ⟨endPoint, by simp only [List.mapM_cons, read, tailRead, bind, Except.bind, pure, Except.pure]⟩

/-- The actual invocation fragment produced by the runtime loop. -/
@[expose] def emitInvocation (p : Program) (call : Invocation) (i : Nat) (next : String) : VeIR.Emit Unit := do
  let activation ← VeIR.lowerFunction p call.target (VeIR.firstReturnSlot + i) next
  VeIR.begin s!"invoke{i}"
  VeIR.writeLocal VeIR.invocationSlot (← VeIR.lit i)
  VeIR.enter activation (← call.args.mapM (VeIR.constant ·))

/-- The emitted invocation writes its index, enters the lowered root function
    at its exact first source cursor, and leaves prior return values intact. -/
theorem veir_invokeEntry_steps {calls : List Invocation} {p : Program} {setup body s t : VeIR.Output} {blocks : Blocks}
    {layout : MemoryLayout} {mod : VeIRModule} {trap : VeIRCore.Block}
    {slots first capacity index : Nat} {next : String} {call : Invocation} {remaining : List Invocation}
    {src : RunResult} {start : VeIRCore.Frame}
    (env : ExprEnvironment blocks setup body mod layout slots first capacity trap)
    (boundary : InvocationsAt calls blocks setup layout slots first capacity index (call :: remaining) src start)
    (validated : p.validate = .ok ()) (slotsFit : body.nextSlot ≤ slots)
    (invocationBelow : VeIR.invocationSlot < first) (traceBelow : VeIR.traceCountSlot < first) (allocatedFirst : s.firstLocalSlot = first)
    (pool : ConstantsDeclared s) (frontier : first ≤ s.nextSlot)
    (emitted : (emitInvocation p call index next).run s = .ok ((), t)) (extension : OutputExtends t body) :
    ∃ (source : Silmaril.Machine.BNIL.Frame) (fuel : Nat) (out : VeIRCore.Frame), Silmaril.Machine.BNIL.entry p call.target call.args = .ok source ∧
      Steps blocks mod.returnCount start fuel out ∧
      ActivationRelated p calls setup body blocks layout slots first capacity index (VeIR.firstReturnSlot + index) next
        ⟨source, [], src.state⟩ out ∧
      ∀ i < first, i ≠ VeIR.invocationSlot → backingCell out.state .arena i = backingCell start.state .arena i := by
  unfold emitInvocation at emitted
  rw [StateT.run_bind] at emitted
  obtain ⟨⟨activation, allocated⟩, lower, rest⟩ := veir_except_bind_ok emitted
  rw [StateT.run_bind] at rest
  obtain ⟨⟨_, opened⟩, beginRun, rest⟩ := veir_except_bind_ok rest
  rw [StateT.run_bind] at rest
  obtain ⟨⟨indexRef, litOutput⟩, constRun, rest⟩ := veir_except_bind_ok rest
  rw [StateT.run_bind] at rest
  obtain ⟨⟨_, written⟩, storeRun, rest⟩ := veir_except_bind_ok rest
  rw [StateT.run_bind] at rest
  obtain ⟨⟨refs, prepared⟩, argsRun, enterRun⟩ := veir_except_bind_ok rest
  obtain ⟨beginExt, _, beginOpen⟩ := fBegin 0 s!"invoke{index}" [] allocated _ opened (Nat.zero_le _) trivial beginRun
  obtain ⟨constExt, constOpen⟩ := fConst 0 index.toUInt64 64 opened indexRef litOutput (Nat.zero_le _) ⟨Nat.zero_le _, beginOpen⟩ constRun
  obtain ⟨storeExt, storeOpen⟩ := fWrite 0 VeIR.invocationSlot indexRef litOutput _ written (Nat.zero_le _) constOpen storeRun
  obtain ⟨argExt, argOpen⟩ := fListMapM 0 call.args _ (fun v => fConst 0 v 64) written refs prepared
    (Nat.zero_le _) storeOpen argsRun
  obtain ⟨enterExt, _⟩ := fEnter 0 activation refs prepared _ t (Nat.zero_le _) argOpen enterRun
  let preparedExt := enterExt.output.trans extension
  let writtenExt := argExt.output.trans preparedExt
  let litExt := storeExt.output.trans writtenExt
  let openedExt := constExt.output.trans litExt
  let allocatedExt := beginExt.output.trans openedExt
  have lowered := veir_lowerActivation_mono p p.functions.size call.target (VeIR.firstReturnSlot + index) next []
    s allocated activation lower
  obtain ⟨startBlock, mapped, _, _, activePoint⟩ := veir_begin_in_map env.assembly allocated opened s!"invoke{index}" [] beginRun openedExt
  have blockEq : startBlock = start.block := by
    have head : blocks[s!"invoke{index}"]? = some start.block := boundary.position
    exact Option.some.inj (mapped.symm.trans head)
  have atStart : AtPoint blocks opened start := by
    have positioned := activePoint start.state
    rw [blockEq] at positioned
    cases start with
    | mk blk atIndex state =>
      have h : atIndex = 0 := boundary.start
      cases h
      exact positioned
  have allocatedPool := lowered.1.declared pool
  have openedPool := beginExt.declared allocatedPool
  have litPool := constExt.declared openedPool
  have writtenPool := storeExt.declared litPool
  have openedFirst := beginExt.firstSlot.trans (lowered.1.firstSlot.trans allocatedFirst)
  have litFirst := constExt.firstSlot.trans openedFirst
  have writtenFirst := storeExt.firstSlot.trans litFirst
  obtain ⟨litPoint, indexRead⟩ := invokeConstantRead setup opened litOutput blocks start index.toUInt64 indexRef atStart openedPool
    (litExt.constants.trans env.constantPrefix) boundary.fixed.constants constRun
  have invocationFits : VeIR.invocationSlot < slots := by
    have sLe := lowered.1.output.nextSlot
    have bodyLe := allocatedExt.nextSlot
    omega
  obtain ⟨writeFuel, atWrite, writeSteps, writePoint, writeFixed, writeEffect⟩ := veir_writeLocal_steps
    env.assembly litOutput written start layout slots first capacity VeIR.invocationSlot indexRef index.toUInt64
    litPoint writtenExt litPool (writtenExt.constants.trans env.constantPrefix) litFirst invocationFits
    boundary.fixed indexRead storeRun
  obtain ⟨preparedPoint, argsRead⟩ := invokeConstantsRead setup written prepared blocks atWrite call.args refs writePoint
    storeOpen.2 writtenPool (preparedExt.constants.trans env.constantPrefix) writeFixed.constants argsRun
  have params (fn : Function) (found : p.functions[call.target]? = some fn) : ∀ i ∈ fn.params, i < fn.locals :=
    (veir_program_validated p validated fn (Array.mem_iff_getElem.mpr ⟨call.target,
      (Array.getElem?_eq_some_iff.mp found).1, (Array.getElem?_eq_some_iff.mp found).2⟩)).1.parameterSlots
  obtain ⟨source, childOpened, dest, enterFuel, state, sourceEntry, enterSteps, entered, _, _, foreign, outside, ⟨plan⟩⟩ :=
    veir_enterExpanded_steps env.assembly layout slots first capacity p call.target (VeIR.firstReturnSlot + index)
      p.functions.size next [] activation s allocated prepared t refs call.args atWrite lower allocatedExt extension slotsFit frontier
      params argsRead preparedPoint (argExt.declared writtenPool) (argExt.firstSlot.trans writtenFirst) pool allocatedFirst
      env.constantPrefix writeFixed enterRun
  have low : first ≤ activation.base := lowered.2.1.symm ▸ frontier
  have high : activation.base + activation.locals ≤ slots := Nat.le_trans lowered.2.2 (Nat.le_trans allocatedExt.nextSlot slotsFit)
  have unchangedBuffers (b : Buffer) (notArena : b ≠ .arena) (notFlags : b ≠ .localInit) :
      state.memory[b]? = start.state.memory[b]? := (foreign b notArena notFlags).trans (writeEffect.foreign b notArena notFlags)
  have keepCount : backingCell state .arena VeIR.traceCountSlot = backingCell start.state .arena VeIR.traceCountSlot := by
    rw [outside .arena _ (.inl (by omega))]
    exact writeEffect.frameCell .arena _ (by decide)
  have keptIndex : backingCell state .arena VeIR.invocationSlot = some index.toUInt64 := by
    rw [outside .arena _ (.inl (by omega)), writeEffect.wordCells, ite_eq_left rfl]
  obtain ⟨trace, sourceEvents, events, tags⟩ := boundary.trace
  refine ⟨source, writeFuel + enterFuel, ⟨dest, 0, state⟩, sourceEntry, writeSteps.trans enterSteps, ?_, ?_⟩
  · exact plan.related validated entered low high .nil (.nil _) (boundary.memory.ofUnchangedBuffers unchangedBuffers)
      (events.ofUnchangedBuffers (unchangedBuffers .trace (by decide) (by decide)) keepCount) sourceEvents tags keptIndex
  · intro i below other
    exact (outside .arena i (.inl (by omega))).trans (writeEffect.frameCell .arena i other)

private def nextInvocationLabel (count index : Nat) : String :=
  if index + 1 < count then s!"invoke{index + 1}" else "finish"

private def emitInvocationList (p : Program) (count : Nat) : List (Invocation × Nat) → VeIR.Emit Unit
  | [] => pure ()
  | (call, index) :: more => do
    emitInvocation p call index (nextInvocationLabel count index)
    emitInvocationList p count more

private def emitRuntimeTail (layout : MemoryLayout) (count capacity : Nat) : VeIR.Emit (List Ref) := do
  VeIR.begin "trap"
  VeIR.writeLocal VeIR.trapSlot (← VeIR.lit 1)
  VeIR.branch "finish"
  unless (← get).resumes.isEmpty do VeIR.memoryRuntime layout capacity
  VeIR.begin "finish"
  let results ← VeIR.resultWire layout count capacity
  VeIR.terminate (.ret results)
  return results

private theorem invokeList_eq_forIn (p : Program) (count : Nat) (items : List (Invocation × Nat)) :
    (forIn items PUnit.unit fun (call, index) _ => do
      emitInvocation p call index (nextInvocationLabel count index)
      return .yield PUnit.unit : VeIR.Emit PUnit) =
    (emitInvocationList p count items >>= fun _ => pure PUnit.unit) := by
  induction items with
  | nil => simp [emitInvocationList]
  | cons item items ih =>
    rcases item with ⟨call, i⟩
    simp only [List.forIn_cons, emitInvocationList, bind_assoc, pure_bind, ih]

private theorem runtime_eq_invocationList (p : Program) (layout : MemoryLayout) (calls : List Invocation) (cap : Nat) :
    VeIR.runtime p layout calls cap =
      (emitInvocationList p calls.length calls.zipIdx >>= fun _ => emitRuntimeTail layout calls.length cap) := by
  have eq := invokeList_eq_forIn p calls.length calls.zipIdx
  have seq := congrArg (fun action => action >>= fun _ => emitRuntimeTail layout calls.length cap) eq
  simp only [emitInvocation, nextInvocationLabel, emitRuntimeTail, bind_assoc, pure_bind] at seq
  exact seq

private theorem invokeMono (p : Program) (call : Invocation) (index : Nat) (next : String) :
    FencedBuild 0 (fun _ => True) (emitInvocation p call index next) (fun _ _ => True) := by
  have lower : FencedBuild 0 (fun _ => True) (VeIR.lowerFunction p call.target (VeIR.firstReturnSlot + index) next)
      (fun _ _ => True) := by
    intro s activation t _ _ emitted
    have h := veir_lowerActivation_mono p p.functions.size call.target (VeIR.firstReturnSlot + index) next [] s t activation emitted
    exact ⟨h.1.weaken (Nat.zero_le _), trivial⟩
  unfold emitInvocation
  refine FencedBuild.bind lower fun activation => ?_
  refine FencedBuild.bind (fBegin 0 _ []) fun _ => ?_
  refine FencedBuild.bind (fConst _ _ _) fun indexRef => FencedBuild.bind (fWrite _ _ indexRef) fun _ => ?_
  exact FencedBuild.bind (fListMapM 0 call.args _ (fun w => fConst 0 w 64)) fun refs => fEnter 0 activation refs

private theorem invokeListMono (p : Program) (count : Nat) (items : List (Invocation × Nat)) :
    FencedBuild 0 (fun _ => True) (emitInvocationList p count items) (fun _ _ => True) := by
  induction items with
  | nil => exact fPure _ _ _
  | cons item items ih =>
    rcases item with ⟨call, i⟩
    unfold emitInvocationList
    exact FencedBuild.bind (invokeMono p call i (nextInvocationLabel count i)) fun _ => ih

private theorem emitRuntimeTailMono (layout : MemoryLayout) (count cap : Nat) :
    EmitMono (fun _ => True) (emitRuntimeTail layout count cap) (fun _ _ => True) := by
  have write (ref : Ref) : OpenEmit (VeIR.writeLocal VeIR.trapSlot ref) := by
    intro s r t op emitted
    obtain ⟨ext, _, opened⟩ := fWrite 0 VeIR.trapSlot ref s r t (Nat.zero_le _) ⟨Nat.zero_le _, op⟩ emitted
    exact ⟨ext.output, opened⟩
  have openConst := veir_constant_mono 1 64
  have state : EmitMono (fun _ => True) (get : VeIR.Emit VeIR.Output) (fun _ _ => True) := by
    intro s r t _ emitted
    rw [StateT.run_get] at emitted
    cases Except.ok.inj emitted
    exact ⟨OutputExtends.refl _, trivial⟩
  unfold emitRuntimeTail
  refine EmitMono.bind (veir_begin_mono _ _) fun _ => EmitMono.bind openConst fun one => ?_
  refine EmitMono.bind (write one) fun _ => EmitMono.bind (sealBranch _ _) fun _ => ?_
  refine EmitMono.bind state fun snapshot => ?_
  have finish : EmitMono (fun _ => True) (do
      VeIR.begin "finish"
      let refs ← VeIR.resultWire layout count cap
      VeIR.terminate (.ret refs)
      return refs : VeIR.Emit (List Ref)) (fun _ _ => True) := by
    refine EmitMono.bind (veir_begin_mono _ _) fun _ => EmitMono.bind (veir_resultWire_mono layout count cap) fun refs => ?_
    refine EmitMono.bind (veir_terminate_mono (.ret refs)) fun _ => ?_
    intro s r t _ emitted
    cases Except.ok.inj emitted
    exact ⟨OutputExtends.refl _, trivial⟩
  split
  · exact finish
  · exact EmitMono.bind (veir_memoryRuntime_mono layout cap) fun _ => finish

private theorem invokeListMember (p : Program) (count : Nat) (items : List (Invocation × Nat))
    (call : Invocation) (index : Nat) (member : (call, index) ∈ items)
    (s t : VeIR.Output) (emitted : (emitInvocationList p count items).run s = .ok ((), t)) :
    ∃ before after, ActivationExtends 0 s before ∧ OutputExtends after t ∧
      (emitInvocation p call index (nextInvocationLabel count index)).run before = .ok ((), after) := by
  induction items generalizing s with
  | nil => simp at member
  | cons head items ih =>
    rcases head with ⟨here, i⟩
    rw [emitInvocationList, StateT.run_bind] at emitted
    obtain ⟨⟨_, mid⟩, headRun, tailRun⟩ := veir_except_bind_ok emitted
    rcases List.mem_cons.mp member with same | later
    · cases Prod.mk.inj same with
      | intro heq ieq =>
        subst here
        subst i
        have ext := invokeListMono p count items mid () t (Nat.zero_le _) trivial tailRun
        exact ⟨s, mid, ActivationExtends.refl _ _, ext.1.output, headRun⟩
    · have ext := invokeMono p here i (nextInvocationLabel count i) s () mid (Nat.zero_le _) trivial headRun
      obtain ⟨before, after, hBefore, hAfter, target⟩ := ih later mid tailRun
      exact ⟨before, after, ext.1.trans hBefore, hAfter, target⟩

/-- Each indexed invocation in the input list has its exact emitted block in
    the final body, with the original slot frontier and constant-pool facts. -/
theorem veir_runtime_invocation_emitted (p : Program) (layout : MemoryLayout) (calls : List Invocation)
    (capacity : Nat) (initial body : VeIR.Output) (wire : List Ref)
    (runtime : (VeIR.runtime p layout calls capacity).run initial = .ok (wire, body))
    (call : Invocation) (index : Nat) (member : (call, index) ∈ calls.zipIdx) :
    ∃ before after, ActivationExtends 0 initial before ∧ OutputExtends after body ∧
      (emitInvocation p call index (if index + 1 < calls.length then s!"invoke{index + 1}" else "finish")).run before =
        .ok ((), after) := by
  rw [runtime_eq_invocationList, StateT.run_bind] at runtime
  obtain ⟨⟨_, remainder⟩, emitted, suffix⟩ := veir_except_bind_ok runtime
  obtain ⟨before, after, beforeExt, loopExt, invocation⟩ := invokeListMember p calls.length calls.zipIdx call index member initial remainder emitted
  have tailExt := emitRuntimeTailMono layout calls.length capacity remainder wire body trivial suffix
  exact ⟨before, after, beforeExt, loopExt.trans tailExt.1, invocation⟩

/-- The suffix index determines the actual static invocation and its next
    boundary in the full compiled call list. -/
theorem veir_invocation_suffix (calls : List Invocation) (index : Nat) (call : Invocation)
    (rest : List Invocation) (suffix : calls.drop index = call :: rest) :
    (call, index) ∈ calls.zipIdx ∧ index < calls.length ∧
      (if index + 1 < calls.length then s!"invoke{index + 1}" else "finish") =
        (if rest.isEmpty then "finish" else s!"invoke{index + 1}") := by
  have length := congrArg List.length suffix
  rw [List.length_drop, List.length_cons] at length
  have bounded : index < calls.length := by omega
  have first := (List.cons.inj ((List.drop_eq_getElem_cons bounded).symm.trans suffix)).1
  have member : (call, index) ∈ calls.zipIdx := by
    simp only [List.mk_mem_zipIdx_iff_getElem?]
    exact List.getElem?_eq_some_iff.mpr ⟨bounded, first⟩
  refine ⟨member, bounded, ?_⟩
  cases rest with
  | nil => simp [show ¬ index + 1 < calls.length by simp at length; omega]
  | cons x xs => simp [show index + 1 < calls.length by simp at length; omega]

/-- Read an invocation's own label and block-argument arity from its exact
    lowering, without executing or assuming an activation or memory lemma. -/
theorem veir_runtime_invoke_boundary {p : Program} {setup body : VeIR.Output} {mod : VeIRModule} {blocks : Blocks}
    (assembly : BodyAssembly setup body mod blocks) (s t : VeIR.Output) (call : Invocation) (i : Nat) (next : String)
    (run : (emitInvocation p call i next).run s = .ok ((), t)) (extension : OutputExtends t body) :
    ∃ dest : VeIRCore.Block, blocks[s!"invoke{i}"]? = some dest ∧ dest.args = [] := by
  unfold emitInvocation at run
  rw [StateT.run_bind] at run
  obtain ⟨⟨activation, allocated⟩, _, rest⟩ := veir_except_bind_ok run
  rw [StateT.run_bind] at rest
  obtain ⟨⟨_, opened⟩, beginRun, rest⟩ := veir_except_bind_ok rest
  rw [StateT.run_bind] at rest
  obtain ⟨⟨indexRef, litOutput⟩, constRun, rest⟩ := veir_except_bind_ok rest
  rw [StateT.run_bind] at rest
  obtain ⟨⟨_, written⟩, storeRun, rest⟩ := veir_except_bind_ok rest
  rw [StateT.run_bind] at rest
  obtain ⟨⟨refs, prepared⟩, argsRun, enterRun⟩ := veir_except_bind_ok rest
  obtain ⟨_, _, beginOpen⟩ := fBegin 0 s!"invoke{i}" [] allocated _ opened (Nat.zero_le _) trivial beginRun
  obtain ⟨constExt, constOpen⟩ := fConst 0 i.toUInt64 64 opened indexRef litOutput (Nat.zero_le _) ⟨Nat.zero_le _, beginOpen⟩ constRun
  obtain ⟨storeExt, storeOpen⟩ := fWrite 0 VeIR.invocationSlot indexRef litOutput _ written (Nat.zero_le _) constOpen storeRun
  obtain ⟨argExt, argOpen⟩ := fListMapM 0 call.args _ (fun v => fConst 0 v 64) written refs prepared (Nat.zero_le _) storeOpen argsRun
  obtain ⟨enterExt, _⟩ := fEnter 0 activation refs prepared _ t (Nat.zero_le _) argOpen enterRun
  have tail := constExt.output.trans (storeExt.output.trans (argExt.output.trans (enterExt.output.trans extension)))
  obtain ⟨dest, mapped, noArgs, _, _⟩ := veir_begin_in_map assembly allocated opened s!"invoke{i}" [] beginRun tail
  exact ⟨dest, mapped, noArgs⟩

private theorem returnBoundary {setup body : VeIR.Output} {mod : VeIRModule} {blocks : Blocks}
    (assembly : BodyAssembly setup body mod blocks) (s : VeIR.Output) (layout : MemoryLayout) (count cap : Nat) (refs : List Ref)
    (emitted : ((do
      VeIR.begin "finish"
      let result ← VeIR.resultWire layout count cap
      VeIR.terminate (.ret result)
      return result) : VeIR.Emit (List Ref)).run s = .ok (refs, body)) :
    ∃ dest : VeIRCore.Block, blocks["finish"]? = some dest ∧ dest.args = [] := by
  rw [StateT.run_bind] at emitted
  obtain ⟨⟨_, opened⟩, beginRun, rest⟩ := veir_except_bind_ok emitted
  rw [StateT.run_bind] at rest
  obtain ⟨⟨result, wired⟩, wireRun, rest⟩ := veir_except_bind_ok rest
  rw [StateT.run_bind] at rest
  obtain ⟨⟨_, closed⟩, terminateRun, finish⟩ := veir_except_bind_ok rest
  change Except.ok (result, closed) = .ok (refs, body) at finish
  cases Except.ok.inj finish
  obtain ⟨_, ready⟩ := veir_begin_mono "finish" [] s _ opened trivial beginRun
  obtain ⟨grow, openWire⟩ := veir_resultWire_mono layout count cap opened refs wired ready wireRun
  obtain ⟨close, _⟩ := veir_terminate_mono (.ret refs) wired _ body openWire terminateRun
  obtain ⟨dest, mapped, noArgs, _, _⟩ := veir_begin_in_map assembly s opened "finish" [] beginRun (grow.trans close)
  exact ⟨dest, mapped, noArgs⟩

/-- The emitted finish boundary has no SSA block parameters, whether or not
    a shared memory runtime was needed for this module. -/
theorem veir_runtime_finish_boundary {p : Program} {setup body : VeIR.Output} {mod : VeIRModule} {blocks : Blocks}
    (assembly : BodyAssembly setup body mod blocks) (s : VeIR.Output) (layout : MemoryLayout)
    (calls : List Invocation) (cap : Nat) (refs : List Ref)
    (emitted : (VeIR.runtime p layout calls cap).run s = .ok (refs, body)) :
    ∃ dest : VeIRCore.Block, blocks["finish"]? = some dest ∧ dest.args = [] := by
  rw [runtime_eq_invocationList, StateT.run_bind] at emitted
  obtain ⟨⟨_, afterInvokes⟩, _, tail⟩ := veir_except_bind_ok emitted
  change (emitRuntimeTail layout calls.length cap).run afterInvokes = .ok (refs, body) at tail
  unfold emitRuntimeTail at tail
  rw [StateT.run_bind] at tail
  obtain ⟨⟨_, trap⟩, _, tail⟩ := veir_except_bind_ok tail
  rw [StateT.run_bind] at tail
  obtain ⟨⟨_, trapLit⟩, _, tail⟩ := veir_except_bind_ok tail
  rw [StateT.run_bind] at tail
  obtain ⟨⟨_, trapWritten⟩, _, tail⟩ := veir_except_bind_ok tail
  rw [StateT.run_bind] at tail
  obtain ⟨⟨_, trapClosed⟩, _, tail⟩ := veir_except_bind_ok tail
  rw [StateT.run_bind, StateT.run_get, pure_bind] at tail
  split at tail
  · exact returnBoundary assembly trapClosed layout calls.length cap refs tail
  · rw [StateT.run_bind] at tail
    obtain ⟨⟨_, afterAccess⟩, _, tail⟩ := veir_except_bind_ok tail
    exact returnBoundary assembly afterAccess layout calls.length cap refs tail

/-- The emitted invocation list simulates `runInvocations`, including
    preservation of the prior return slots, using the shared access runtime. -/
theorem veir_runtime_invocations_steps {p : Program} {setup body : VeIR.Output} {blocks : Blocks}
    {layout : MemoryLayout} {mod : VeIRModule} {trap : VeIRCore.Block}
    {slots capacity sourceFuel : Nat} (calls : List Invocation) (wire : List Ref)
    (env : ExprEnvironment blocks setup body mod layout slots (VeIR.firstReturnSlot + calls.length) capacity trap)
    (valid : layout.valid = true) (validated : p.validate = .ok ()) (slotsFit : body.nextSlot ≤ slots)
    (emitted : (VeIR.runtime p layout calls capacity).run
      {firstLocalSlot := VeIR.firstReturnSlot + calls.length, nextSlot := VeIR.firstReturnSlot + calls.length} = .ok (wire, body))
    (phiEnv : PhiEnvironment setup layout slots (VeIR.firstReturnSlot + calls.length) mod)
    (accessRuntime : AccessRuntimeAvailable blocks setup layout mod.returnCount slots (VeIR.firstReturnSlot + calls.length)
      capacity body.resumes)
    (initial : Silmaril.Machine.BNIL.State) (start : VeIRCore.Frame)
    (boundary : InvocationsAt calls blocks setup layout slots (VeIR.firstReturnSlot + calls.length) capacity 0 calls ⟨#[], initial⟩ start)
    (nonBudget : runInvocations p layout calls initial sourceFuel ≠ .error "instruction budget exhausted") :
    ∃ fuel out, Steps blocks mod.returnCount start fuel out ∧
      match runInvocations p layout calls initial sourceFuel with
      | .ok result => if result.state.trace.size ≤ capacity then
          InvocationsAt calls blocks setup layout slots (VeIR.firstReturnSlot + calls.length) capacity calls.length [] result out
        else ActivationTrap blocks setup layout slots (VeIR.firstReturnSlot + calls.length) capacity out
      | .error _ => ActivationTrap blocks setup layout slots (VeIR.firstReturnSlot + calls.length) capacity out := by
  let first := VeIR.firstReturnSlot + calls.length
  let initialOutput : VeIR.Output := {firstLocalSlot := first, nextSlot := first}
  have pool : ConstantsDeclared initialOutput := by
    intro bits word ref found
    change ({} : Std.HashMap (Nat × UInt64) Ref)[(bits, word)]? = some ref at found
    simp at found
  have frontier : initialOutput.nextSlot = first := rfl
  have invocationBelow : VeIR.invocationSlot < first := by
    have h : VeIR.invocationSlot < VeIR.firstReturnSlot := by decide
    omega
  have traceBelow : VeIR.traceCountSlot < first := by
    have h : VeIR.traceCountSlot < VeIR.firstReturnSlot := by decide
    omega
  apply veir_invocations_steps blocks mod.returnCount slots first capacity sourceFuel calls _ initial start valid boundary nonBudget
  intro index call remaining partialResult invoke suffix matched budget
  obtain ⟨member, indexBound, nextEq⟩ := veir_invocation_suffix calls index call remaining suffix
  let label := if remaining.isEmpty then "finish" else s!"invoke{index + 1}"
  obtain ⟨before, after, prior, extension, fragment⟩ :=
    veir_runtime_invocation_emitted p layout calls capacity initialOutput body wire emitted call index member
  rw [nextEq] at fragment
  have destination : ∃ dest : VeIRCore.Block, blocks[label]? = some dest ∧ dest.args = [] := by
    cases rest : remaining with
    | nil =>
      simpa only [label, rest, List.isEmpty_nil, ite_true] using
        veir_runtime_finish_boundary env.assembly initialOutput layout calls capacity wire emitted
    | cons next tail =>
      have tailSuffix : calls.drop (index + 1) = next :: tail := by
        simp only [← List.drop_drop, suffix, List.drop_succ_cons, List.drop_zero, rest]
      obtain ⟨nextMember, _, _⟩ := veir_invocation_suffix calls (index + 1) next tail tailSuffix
      obtain ⟨s, t, _, ext, fragment⟩ := veir_runtime_invocation_emitted p layout calls capacity initialOutput body wire emitted
        next (index + 1) nextMember
      simpa only [label, rest, List.isEmpty_cons, Bool.false_eq_true, ite_false] using
        veir_runtime_invoke_boundary env.assembly s t next (index + 1) _ fragment ext
  obtain ⟨dest, mapped, noArgs⟩ := destination
  obtain ⟨source, entryFuel, started, entered, ranEntry, ready, retained⟩ :=
    veir_invokeEntry_steps env matched validated slotsFit invocationBelow traceBelow prior.firstSlot (prior.declared pool)
      (show first ≤ before.nextSlot by rw [← frontier]; exact prior.output.nextSlot) fragment extension
  let cfg : SourceConfig := ⟨source, [], partialResult.state⟩
  have evaluated : run p layout call.tag call.target call.args partialResult.state sourceFuel =
      sourceRun p layout call.tag sourceFuel cfg := by
    rw [veir_run_eq_sourceRun]
    simp only [valid, ite_true, entered, bind, Except.bind, cfg]
  rw [evaluated] at budget ⊢
  have reserved : VeIR.memoryResultSlot < first := Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right _ _)
  have resultReserved : VeIR.firstReturnSlot + index < first := Nat.add_lt_add_left indexBound _
  have resultNotTrace : VeIR.firstReturnSlot + index ≠ VeIR.traceCountSlot := by
    have runtimeBelow : VeIR.traceCountSlot < VeIR.firstReturnSlot := by decide
    omega
  obtain ⟨actFuel, out, ranActivation, observed⟩ := veir_lowerActivation_steps env phiEnv accessRuntime validated
    slotsFit reserved resultReserved resultNotTrace dest mapped noArgs sourceFuel cfg started
    ⟨call, List.mk_mem_zipIdx_iff_getElem?.mp member, rfl⟩ ready budget
  refine ⟨entryFuel + actFuel, out, ranEntry.trans ranActivation, ?_⟩
  cases result : sourceRun p layout call.tag sourceFuel cfg with
  | error _ => rw [result] at observed; exact observed
  | ok value =>
    rcases value with ⟨word, state⟩
    rw [result] at observed
    by_cases fits : state.trace.size ≤ capacity
    · simp only [ite_eq_left fits] at observed ⊢
      obtain ⟨returned, prior⟩ := observed
      refine ⟨returned.block, returned.index, ?_, returned.fixed, returned.memory, returned.events, ?_, ?_⟩
      · simp only [Array.size_push, matched.count]
      · have below : VeIR.trapSlot < first := by
          have h : VeIR.trapSlot < VeIR.memoryResultSlot := by decide
          omega
        have different : VeIR.trapSlot ≠ VeIR.firstReturnSlot + index := by
          have h : VeIR.trapSlot < VeIR.firstReturnSlot := by decide
          omega
        exact (prior VeIR.trapSlot (.inl rfl) below different).trans
          ((retained VeIR.trapSlot below (by decide)).trans matched.trapClear)
      · intro i v looked
        change (partialResult.returns.push word)[i]? = some v at looked
        by_cases already : i < index
        · have earlier : i < partialResult.returns.size := matched.count.symm ▸ already
          rw [Array.getElem?_push_lt earlier] at looked
          have priorBound : VeIR.firstReturnSlot + i < first := by dsimp [first]; omega
          have other : VeIR.firstReturnSlot + i ≠ VeIR.invocationSlot := by
            have h : VeIR.invocationSlot < VeIR.firstReturnSlot := by decide
            omega
          have framed := prior (VeIR.firstReturnSlot + i) (.inr (Nat.le_add_right _ _)) priorBound (by omega)
          exact framed.trans ((retained _ priorBound other).trans
            (matched.results i v ((Array.getElem?_eq_getElem earlier).trans looked)))
        · have bound := (Array.getElem?_eq_some_iff.mp looked).1
          rw [Array.size_push, matched.count] at bound
          have eq : i = index := by omega
          subst i
          have pushWord : (partialResult.returns.push word)[index]? = some word := matched.count ▸ Array.getElem?_push_size
          have same : word = v := Option.some.inj (pushWord.symm.trans looked)
          exact same ▸ returned.value
    · simpa only [ite_eq_right fits] using observed

end Silmaril.Proofs.Machine.BNIL.VeIRSound
