module

public import Silmaril.Proofs.Machine.BNIL.VeIRActivationLowering
import all Silmaril.Proofs.Machine.BNIL.VeIRActivationLowering
import all Silmaril.Proofs.Machine.BNIL.VeIRBuilder
import all Silmaril.Proofs.Machine.BNIL.VeIRExpr
import all Silmaril.Proofs.Machine.BNIL.VeIRMemory
import all Silmaril.Proofs.Machine.BNIL.VeIRSource

public section

namespace Silmaril.Proofs.Machine.BNIL.VeIRSound

open Silmaril.Machine.BNIL VeIRCore

/-- A compiled direct call saves a concrete continuation block. Resuming it
    requires no SSA block arguments and begins with an empty local cache. -/
structure CallContinuation (blocks : Blocks) (first : Nat) where
  base : Nat
  output : VeIR.Output
  block : VeIRCore.Block
  label : String
  mapped : blocks[label]? = some block
  noArgs : block.args = []
  point : ∀ st, AtPoint blocks output ⟨block, 0, st⟩
  openBlock : OpenPoint output
  pool : ConstantsDeclared output
  firstSlot : output.firstLocalSlot = first
  cacheEmpty : output.localValues = {}

/-- The source interpreter's stack is represented by strictly lower caller
    slices and statically allocated target continuations. -/
inductive CallStackMatches (blocks : Blocks) (first : Nat) (target : VeIRCore.State) :
    Nat → List (Silmaril.Machine.BNIL.Frame × Nat) → List (CallContinuation blocks first) → Prop where
  | nil (base : Nat) : CallStackMatches blocks first target base [] []
  | cons {base : Nat} {source : Silmaril.Machine.BNIL.Frame} {slot : Nat}
      {rest : List (Silmaril.Machine.BNIL.Frame × Nat)} {continuation : CallContinuation blocks first}
      {continuations : List (CallContinuation blocks first)}
      (firstSlot : first ≤ continuation.base)
      (below : continuation.base + source.vars.size ≤ base)
      (resultInCaller : slot < source.vars.size)
      (caller : LocalsMatch target continuation.base source.vars)
      (outer : CallStackMatches blocks first target continuation.base rest continuations) :
      CallStackMatches blocks first target base ((source, slot) :: rest) (continuation :: continuations)

/-- Entering a higher slice does not change the suspended call stack. -/
theorem CallStackMatches.weaken {blocks : Blocks} {first base next : Nat} {state : VeIRCore.State}
    {src : List (Silmaril.Machine.BNIL.Frame × Nat)} {tgt : List (CallContinuation blocks first)}
    (matched : CallStackMatches blocks first state base src tgt) (larger : base ≤ next) :
    CallStackMatches blocks first state next src tgt := by
  cases matched with
  | nil => exact .nil _
  | cons firstSlot below resultInCaller caller outer =>
    exact .cons firstSlot (Nat.le_trans below larger) resultInCaller caller outer

/-- Any fragment that frames the lower slots frames the suspended callers. -/
theorem CallStackMatches.ofSlotsBelow {blocks : Blocks} {first base : Nat} {before after : VeIRCore.State}
    {src : List (Silmaril.Machine.BNIL.Frame × Nat)} {tgt : List (CallContinuation blocks first)}
    (matched : CallStackMatches blocks first before base src tgt)
    (preserves : ∀ b i, i < base → backingCell after b i = backingCell before b i) :
    CallStackMatches blocks first after base src tgt := by
  induction matched with
  | nil => exact .nil _
  | @cons base source slot rest continuation continuations firstSlot below resultInCaller caller outer ih =>
    exact .cons firstSlot below resultInCaller (caller.ofSlotsBelow below preserves)
      (ih fun b i h => preserves b i (by omega))

private theorem CallStackMatches.ofMemoryEq {blocks : Blocks} {first base : Nat} {before after : VeIRCore.State}
    {src : List (Silmaril.Machine.BNIL.Frame × Nat)} {tgt : List (CallContinuation blocks first)}
    (matched : CallStackMatches blocks first before base src tgt) (memory : after.memory = before.memory) :
    CallStackMatches blocks first after base src tgt :=
  matched.ofSlotsBelow (fun _ _ _ => by simp only [backingCell, memory])

private theorem ExprFrameReady.atEmptyEntry {blocks : Blocks} {setup : VeIR.Output} {layout : MemoryLayout}
    {slots first cap base : Nat} {vars : Array (Option UInt64)} {out : VeIR.Output} {frame : VeIRCore.Frame}
    (point : AtPoint blocks out frame) (opened : OpenPoint out) (pool : ConstantsDeclared out)
    (firstSlot : out.firstLocalSlot = first) (cache : out.localValues = {})
    (fixed : ActivationFixed setup layout slots first cap frame.state)
    (locals : LocalsMatch frame.state base vars) :
    ExprFrameReady blocks setup layout slots first cap base vars out frame :=
  ⟨point, opened, pool, firstSlot, fixed, locals, emptyCacheMatches cache, emptyCacheOlder cache⟩

/-- A source direct call stores the normalized caller frame at the next
    instruction and makes the initialized callee frame active. -/
theorem veir_sourceStep_call (p : Program) (layout : MemoryLayout) (tag : UInt64) (cfg : SourceConfig)
    (block : Silmaril.Machine.BNIL.Block) (locals : Array (Option UInt64)) (dst child : Nat) (args : List Expr)
    (found : cfg.frame.func.blocks.find? (·.label == cfg.frame.pc) = some block)
    (phi : sourceBlockLocals cfg.frame block = .ok locals)
    (statement : block.body[cfg.frame.index]? = some (.call dst child args)) :
    sourceStep p layout tag cfg = (do
      let words ← args.mapM (eval locals)
      let callee ← entry p child words
      let caller := {cfg.frame with index := cfg.frame.index + 1, vars := locals}
      return .next ⟨callee, (caller, dst) :: cfg.stack, cfg.state⟩) := by
  simp only [sourceBlockLocals] at phi
  unfold sourceStep sourceIteration
  dsimp only
  rw [found]
  dsimp only
  split at phi
  · rename_i h
    simp only [h, ite_true, phi, statement]
    simp only [bind, Except.bind, pure, Except.pure]
    cases args.mapM (eval locals) with
    | error _ => rfl
    | ok words =>
      dsimp only
      cases entry p child words <;> rfl
  · rename_i h
    cases Except.ok.inj phi
    simp only [h, statement]
    simp only [bind, Except.bind, pure, Except.pure]
    cases args.mapM (eval cfg.frame.vars) with
    | error _ => rfl
    | ok words =>
      dsimp only
      cases entry p child words <;> rfl

/-- A successful source tail call keeps the stack and shared memory and
    makes the initialized child frame active. -/
theorem veir_sourceStep_tailCall (p : Program) (layout : MemoryLayout) (tag : UInt64) (cfg : SourceConfig)
    (block : Silmaril.Machine.BNIL.Block) (locals : Array (Option UInt64)) (child : Nat) (args : List Expr)
    (found : cfg.frame.func.blocks.find? (·.label == cfg.frame.pc) = some block)
    (phi : sourceBlockLocals cfg.frame block = .ok locals)
    (noStatement : block.body[cfg.frame.index]? = none) (term : block.term = .tailCall child args) :
    sourceStep p layout tag cfg = (do
      let words ← args.mapM (eval locals)
      let callee ← entry p child words
      return .next ⟨callee, cfg.stack, cfg.state⟩) := by
  simp only [sourceBlockLocals] at phi
  unfold sourceStep sourceIteration
  dsimp only
  rw [found]
  dsimp only
  split at phi
  · rename_i h
    simp only [h, ite_true, phi, noStatement, term]
    simp only [bind, Except.bind, pure, Except.pure]
    cases args.mapM (eval locals) with
    | error _ => rfl
    | ok words =>
      dsimp only
      cases entry p child words <;> rfl
  · rename_i h
    cases Except.ok.inj phi
    simp only [h, noStatement, term]
    simp only [bind, Except.bind, pure, Except.pure]
    cases args.mapM (eval cfg.frame.vars) with
    | error _ => rfl
    | ok words =>
      dsimp only
      cases entry p child words <;> rfl

private theorem mapM_ok_length {α β : Type} (f : α → Except String β) (xs : List α) (ys : List β)
    (ran : xs.mapM f = .ok ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => cases Except.ok.inj ran; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at ran
    obtain ⟨y, _, remains⟩ := veir_except_bind_ok ran
    obtain ⟨tail, tailRun, eq⟩ := veir_except_bind_ok remains
    cases Except.ok.inj eq
    simp only [List.length_cons, ih tail tailRun]

private theorem enter_arity {child : VeIR.Instance} {refs : List Ref} {s t : VeIR.Output}
    (emitted : (VeIR.enter child refs).run s = .ok ((), t)) : refs.length = child.params.length := by
  by_cases correct : refs.length = child.params.length
  · exact correct
  · simp only [VeIR.enter, correct, beq_iff_eq] at emitted
    cases emitted

private theorem ExprFrameReady.inRestored {blocks : Blocks} {setup : VeIR.Output} {layout : MemoryLayout}
    {slots first capacity base : Nat} {vars : Array (Option UInt64)} {s t : VeIR.Output} {frame : VeIRCore.Frame}
    (ready : ExprFrameReady blocks setup layout slots first capacity base vars s frame)
    (expansion : ActivationExtends s.blocks.size s t) :
    ExprFrameReady blocks setup layout slots first capacity base vars
      {t with point := s.point, localValues := s.localValues} frame := by
  obtain ⟨_, _, opened⟩ := restoreCaller (n := 0) ⟨Nat.zero_le _, ready.openBlock⟩ expansion
  refine ⟨?_, opened, expansion.declared ready.pool, expansion.firstSlot.trans ready.firstSlot,
    ready.fixed, ready.locals, ready.cache, fun i ref hit => (ready.olderCache i ref hit).mono expansion.output.nextName⟩
  obtain ⟨draft, found, mapped, index⟩ := ready.point
  exact ⟨draft, (expansion.inactive _ (getElem_some_bound found)).trans found, mapped, index⟩

/-- The locals and control location established by source entry. -/
theorem veir_entry_shape (p : Program) (id : Nat) (args : List UInt64)
    (fn : Function) (b : Silmaril.Machine.BNIL.Block) (frame : Silmaril.Machine.BNIL.Frame)
    (function : p.functions[id]? = some fn) (first : fn.blocks[0]? = some b)
    (entered : entry p id args = .ok frame) :
    frame.func = fn ∧ frame.index = 0 ∧ frame.pc = b.label ∧ frame.prev = none ∧ frame.vars.size = fn.locals := by
  unfold entry at entered
  rw [function] at entered
  dsimp only at entered
  rw [first] at entered
  by_cases arity : args.length = fn.params.length
  · simp only [arity, beq_self_eq_true, ite_true] at entered
    cases Except.ok.inj entered
    have size (inputs : List (Nat × UInt64)) (initial : Array (Option UInt64)) :
        (inputs.foldl (fun a pair => a.set! pair.1 (some pair.2)) initial).size = initial.size := by
      induction inputs generalizing initial with
      | nil => rfl
      | cons input rest ih => rw [List.foldl_cons, ih]; simp
    exact ⟨rfl, rfl, rfl, rfl, (size _ _).trans Array.size_replicate⟩
  · simp [Ne.symm arity] at entered
    cases entered

/-- The exact static body and entry cursor attached to a freshly entered
    function. This carries enough information to take the successor step
    without rebuilding or guessing compiler labels. -/
structure ActivationEntryPlan (p : Program) (id result : Nat) (ret : String) (ancestors : List Nat)
    (body : VeIR.Output) (first : Nat) (instance_ : VeIR.Instance) (blocks : Blocks)
    (source : Silmaril.Machine.BNIL.Frame) (opened : VeIR.Output) (dest : VeIRCore.Block) where
  activation : ActivationPlan p id result ret ancestors body first instance_
  entry : ActivationBlockPlan activation blocks activation.sourceEntry
  output : entry.opened = opened
  block : entry.target = dest
  func : source.func = activation.fn
  index : source.index = 0
  label : source.pc = activation.sourceEntry.label
  pred : source.prev = none
  localCount : source.vars.size = activation.fn.locals

/-- A lowered child activation reaches its actual compiled entry block with
    the locals produced by the source interpreter's `entry`. Writes are
    restricted to the child's slice. -/
theorem veir_enterExpanded_steps {blocks : Blocks} {setup body : VeIR.Output} {mod : VeIRModule}
    (assembly : BodyAssembly setup body mod blocks) (layout : MemoryLayout) (slots first capacity : Nat)
    (p : Program) (id result depth : Nat) (ret : String) (ancestors : List Nat) (activation : VeIR.Instance)
    (allocated lowered s t : VeIR.Output) (refs : List Ref) (words : List UInt64) (start : VeIRCore.Frame)
    (loweredRun : (VeIR.lowerActivation p id result ret ancestors depth).run allocated = .ok (activation, lowered))
    (loweredExt : OutputExtends lowered body) (enterExt : OutputExtends t body)
    (fits : body.nextSlot ≤ slots) (localStart : first ≤ allocated.nextSlot)
    (paramSlots : ∀ fn, p.functions[id]? = some fn → ∀ i ∈ fn.params, i < fn.locals)
    (argsRead : refs.mapM (start.state.integer w64) = .ok words)
    (argPoint : AtPoint blocks s start) (pool : ConstantsDeclared s) (firstSlot : s.firstLocalSlot = first)
    (allocatedPool : ConstantsDeclared allocated) (allocatedFirst : allocated.firstLocalSlot = first)
    (constantPrefix : body.constantDecls.toList <+: setup.constantDecls.toList)
    (fixed : ActivationFixed setup layout slots first capacity start.state)
    (emitted : (VeIR.enter activation refs).run s = .ok ((), t)) :
    ∃ sourceFrame opened dest fuel out, entry p id words = .ok sourceFrame ∧
      Steps blocks mod.returnCount start fuel ⟨dest, 0, out⟩ ∧
      ExprFrameReady blocks setup layout slots first capacity activation.base sourceFrame.vars opened ⟨dest, 0, out⟩ ∧
      blocks[activation.entryBlock]? = some dest ∧ out.values = start.state.values ∧
      (∀ b : Buffer, b ≠ .arena → b ≠ .localInit → out.memory[b]? = start.state.memory[b]?) ∧
      (∀ (b : Buffer) (i : Nat), i < activation.base ∨ activation.base + activation.locals ≤ i →
        backingCell out b i = backingCell start.state b i) ∧
      Nonempty (ActivationEntryPlan p id result ret ancestors body first activation blocks sourceFrame opened dest) := by
  have expanded := veir_lowerActivation_mono p depth id result ret ancestors allocated lowered activation loweredRun
  obtain ⟨plan⟩ := veir_activationPlan p id result depth ret ancestors allocated lowered body first activation
    allocatedPool allocatedFirst loweredExt loweredRun
  obtain ⟨blockPlan⟩ := veir_activationBlockPlan assembly plan 0 plan.sourceEntry plan.sourceEntryAt
  have argsCount : words.length = plan.fn.params.length := by
    have count := (mapM_ok_length (start.state.integer w64) refs words argsRead).trans (enter_arity emitted)
    rw [plan.parameters, List.length_map] at count
    exact count
  have entrySuccess : ∃ frame, entry p id words = .ok frame := by
    unfold entry
    rw [plan.sourceFunction]
    dsimp only
    rw [plan.sourceEntryAt]
    simp [argsCount, pure, Except.pure]
  obtain ⟨sourceFrame, initialized⟩ := entrySuccess
  have targetEntry : blocks[activation.entryBlock]? = some blockPlan.target := plan.entryName.symm ▸ blockPlan.mapped
  have base : first ≤ activation.base := expanded.2.1.symm ▸ localStart
  have till : activation.base + activation.locals ≤ slots :=
    Nat.le_trans expanded.2.2 (Nat.le_trans loweredExt.nextSlot fits)
  obtain ⟨fuel, out, ran, locals, fixedAfter, values, memory, outside⟩ :=
    veir_callEntry_steps assembly start s t activation refs words p id plan.fn sourceFrame layout slots first capacity
      argPoint enterExt emitted pool (enterExt.constants.trans constantPrefix) firstSlot fixed base till plan.sourceFunction
      initialized plan.parameters plan.localCount (paramSlots _ plan.sourceFunction) argsRead blockPlan.target
      targetEntry blockPlan.noArgs
  obtain ⟨func, index, pc, pred, size⟩ :=
    veir_entry_shape p id words plan.fn plan.sourceEntry sourceFrame plan.sourceFunction plan.sourceEntryAt initialized
  exact ⟨sourceFrame, blockPlan.opened, blockPlan.target, fuel, out, initialized, ran,
    ExprFrameReady.atEmptyEntry (blockPlan.point out) blockPlan.openBlock blockPlan.constants
      blockPlan.firstSlot blockPlan.emptyCache fixedAfter locals,
    targetEntry, values, memory, outside, ⟨⟨plan, blockPlan, rfl, rfl, func, index, pc, pred, size⟩⟩⟩

/-- Execute a direct call through its generated argument and local-reset
    code. The source saves the caller's next instruction; the target saves
    the corresponding empty-cache continuation and keeps the caller slice. -/
theorem veir_directCall_steps {blocks : Blocks} {setup body : VeIR.Output} {mod : VeIRModule}
    {layout : MemoryLayout} {slots first capacity base dst : Nat} {trap : VeIRCore.Block}
    {vars : Array (Option UInt64)} {s t : VeIR.Output} {start : VeIRCore.Frame}
    (env : ExprEnvironment blocks setup body mod layout slots first capacity trap)
    (ready : ExprFrameReady blocks setup layout slots first capacity base vars s start)
    (slice : first ≤ base) (frontier : base + vars.size ≤ s.nextSlot) (slotsFit : body.nextSlot ≤ slots)
    (resultInCaller : dst < vars.size) (traceBelow : VeIR.traceCountSlot < first)
    (p : Program) (id child depth : Nat) (ancestors : List Nat) (args : List Expr)
    (valid : ∀ e ∈ args, e.validate vars.size = .ok ())
    (paramSlots : ∀ fn, p.functions[child]? = some fn → ∀ i ∈ fn.params, i < fn.locals)
    (tag : UInt64) (cfg : SourceConfig) (block : Silmaril.Machine.BNIL.Block)
    (found : cfg.frame.func.blocks.find? (·.label == cfg.frame.pc) = some block)
    (phi : sourceBlockLocals cfg.frame block = .ok vars)
    (statement : block.body[cfg.frame.index]? = some (.call dst child args))
    (saved : List (CallContinuation blocks first)) (stack : CallStackMatches blocks first start.state base cfg.stack saved)
    (memory : ActivationMemory layout cfg.state.memory start.state)
    (trace : Array (Nat × MemEvent)) (events : ActivationTrace capacity trace start.state)
    (built : (activationStatement p id base depth ancestors (.call dst child args)).run s = .ok (PUnit.unit, t))
    (extension : OutputExtends t body) :
    ∃ fuel out, Steps blocks mod.returnCount start fuel out ∧
      match sourceStep p layout tag cfg with
      | .error _ => ActivationTrap blocks setup layout slots first capacity out
      | .ok (.returned _ _) => False
      | .ok (.next next) => ∃ (activation : VeIR.Instance) (entryOutput named lowered : VeIR.Output)
          (continuation : CallContinuation blocks first),
        (VeIR.lowerActivation p child (base + dst) continuation.label (id :: ancestors) depth).run named =
          .ok (activation, lowered) ∧
        continuation.base = base ∧ continuation.output = t ∧
        ExprFrameReady blocks setup layout slots first capacity activation.base next.frame.vars entryOutput out ∧
        CallStackMatches blocks first out.state activation.base next.stack (continuation :: saved) ∧
        ActivationMemory layout next.state.memory out.state ∧ ActivationTrace capacity trace out.state ∧
        (∀ (b : Buffer) (i : Nat), i < first → backingCell out.state b i = backingCell start.state b i) ∧
        first ≤ activation.base ∧ activation.base + activation.locals ≤ slots ∧
        Nonempty (ActivationEntryPlan p child (base + dst) continuation.label (id :: ancestors) body first
          activation blocks next.frame entryOutput out.block) := by
  obtain ⟨afterCall, named, activation, lowered, refs, written, entered, nameRun, callRun, argsRun, enterRun, beginRun⟩ :=
    veir_activationCall_emitted p id base depth dst child ancestors args s t built
  have expanded := veir_lowerActivation_mono p depth child (base + dst) afterCall (id :: ancestors) named lowered activation callRun
  have namedReady := ready.afterFresh nameRun
  have sameSnapshot : named.point = s.point ∧ named.localValues = s.localValues ∧ named.nextSlot = s.nextSlot := by
    rw [veir_fresh] at nameRun
    cases Except.ok.inj nameRun
    exact ⟨rfl, rfl, rfl⟩
  let restored := {lowered with point := s.point, localValues := s.localValues}
  have restoredReady : ExprFrameReady blocks setup layout slots first capacity base vars restored start := by
    simpa only [sameSnapshot.1, sameSnapshot.2.1] using namedReady.inRestored expanded.1
  obtain ⟨argExt, argOpen⟩ := fListMapM 0 args _ (fWord 0 base) restored _ written (Nat.zero_le _)
    ⟨Nat.zero_le _, restoredReady.openBlock⟩ argsRun
  obtain ⟨enterExt, _⟩ := fEnter 0 activation refs written _ entered (Nat.zero_le _) argOpen enterRun
  obtain ⟨beginExt, _, beginOpen⟩ := fBegin 0 afterCall [] entered _ t (Nat.zero_le _) trivial beginRun
  have enteredExt := beginExt.output.trans extension
  have writtenExt := enterExt.output.trans enteredExt
  have ext : OutputExtends restored body := argExt.output.trans writtenExt
  have loweredExt : OutputExtends lowered body :=
    ⟨ext.blocks, ext.constants, ext.resumes, ext.nextName, ext.nextSlot⟩
  have disjoint : base + vars.size ≤ activation.base := by rw [expanded.2.1, sameSnapshot.2.2]; exact frontier
  have namedLocal : first ≤ named.nextSlot := by rw [sameSnapshot.2.2]; omega
  have callerFit : base + vars.size ≤ slots := by
    have a := expanded.2.2
    have b := loweredExt.nextSlot
    omega
  obtain ⟨argFuel, atEnter, argsRan, argsMemory, _, observation⟩ :=
    veir_callArgs_expression_steps env restoredReady slice callerFit args refs valid argsRun writtenExt
  rw [veir_sourceStep_call p layout tag cfg block vars dst child args found phi statement]
  cases evalArgs : args.mapM (eval vars) with
  | error _ =>
    rw [evalArgs] at observation
    exact ⟨argFuel, atEnter, argsRan, observation⟩
  | ok words =>
    rw [evalArgs] at observation
    obtain ⟨atEntry, readArgs⟩ := observation
    obtain ⟨sourceFrame, childOpened, dest, _, out, entryRun, enteredSteps, childReady, _, _, foreign, outside, childPlan⟩ :=
      veir_enterExpanded_steps env.assembly layout slots first capacity p child (base + dst) depth afterCall
        (id :: ancestors) activation named lowered written entered refs words atEnter callRun loweredExt enteredExt slotsFit
        namedLocal paramSlots readArgs atEntry.point atEntry.pool atEntry.firstSlot namedReady.pool namedReady.firstSlot
        env.constantPrefix atEntry.fixed enterRun
    obtain ⟨resume, mapped, noArgs, empty, point⟩ := veir_begin_in_map env.assembly entered t afterCall [] beginRun extension
    let continuation : CallContinuation blocks first :=
      ⟨base, t, resume, afterCall, mapped, noArgs, point, beginOpen,
        beginExt.declared (enterExt.declared atEntry.pool),
        beginExt.firstSlot.trans (enterExt.firstSlot.trans atEntry.firstSlot), empty⟩
    let caller := {cfg.frame with index := cfg.frame.index + 1, vars := vars}
    have callerLocals : LocalsMatch out base caller.vars :=
      atEntry.locals.ofSlotsBelow disjoint (fun b i before => outside b i (.inl before))
    have savedCallers : CallStackMatches blocks first out base cfg.stack saved :=
      (stack.ofMemoryEq argsMemory).ofSlotsBelow (fun b i before => outside b i (.inl (by omega)))
    have sameBuffers (b : Buffer) (notArena : b ≠ .arena) (notFlags : b ≠ .localInit) :
        out.memory[b]? = start.state.memory[b]? := by rw [foreign b notArena notFlags, argsMemory]
    have reserved (b : Buffer) (i : Nat) (below : i < first) :
        backingCell out b i = backingCell start.state b i := by
      rw [outside b i (.inl (by omega))]
      simp only [backingCell, argsMemory]
    have traceCount : backingCell out .arena VeIR.traceCountSlot = backingCell start.state .arena VeIR.traceCountSlot := by
      rw [outside .arena VeIR.traceCountSlot (.inl (by omega))]
      simp only [backingCell, argsMemory]
    refine ⟨_, ⟨dest, 0, out⟩, argsRan.trans enteredSteps, ?_⟩
    simp only [bind, Except.bind, pure, Except.pure]
    rw [entryRun]
    exact ⟨activation, childOpened, named, lowered, continuation, callRun, rfl, rfl, childReady,
      .cons slice disjoint resultInCaller callerLocals savedCallers,
      memory.ofUnchangedBuffers sameBuffers, events.ofUnchangedBuffers (sameBuffers .trace (by decide) (by decide)) traceCount, reserved, by omega,
      Nat.le_trans expanded.2.2 (Nat.le_trans loweredExt.nextSlot slotsFit), childPlan⟩

private theorem LocalsMatch.updateReturned {before after : VeIRCore.State} {base dst : Nat}
    {vars : Array (Option UInt64)} (old : LocalsMatch before base vars) (word : UInt64) (bound : dst < vars.size)
    (written : SlotMatches after (base + dst) (some word))
    (other : ∀ b i, i ≠ base + dst → backingCell after b i = backingCell before b i) :
    LocalsMatch after base (vars.set! dst (some word)) := by
  intro i v read
  by_cases same : i = dst
  · subst i
    rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt bound] at read
    cases Option.some.inj read
    exact written
  · have initial : vars[i]? = some v := by simpa [same, Ne.symm same] using read
    obtain ⟨flag, data⟩ := old i v initial
    exact ⟨(other .localInit (base + i) (by omega)).trans flag,
      fun value eq => (other .arena (base + i) (by omega)).trans (data value eq)⟩

/-- Execute the callee's return and resume the saved caller's actual target
    continuation. The returned value defines exactly the source call's
    destination slot. The outer stack and shared memory survive. -/
theorem veir_returnToCaller_steps {blocks : Blocks} {setup body : VeIR.Output} {mod : VeIRModule}
    {layout : MemoryLayout} {slots first capacity base dst : Nat} {trap : VeIRCore.Block}
    {vars : Array (Option UInt64)} {s t : VeIR.Output} {start : VeIRCore.Frame}
    (env : ExprEnvironment blocks setup body mod layout slots first capacity trap)
    (ready : ExprFrameReady blocks setup layout slots first capacity base vars s start)
    (slice : first ≤ base) (fits : base + vars.size ≤ slots) (traceBelow : VeIR.traceCountSlot < first)
    (e : Expr) (valid : e.validate vars.size = .ok ())
    (p : Program) (fn : Function) (id depth : Nat) (ancestors : List Nat) (site : String)
    (tag : UInt64) (cfg : SourceConfig) (block : Silmaril.Machine.BNIL.Block)
    (found : cfg.frame.func.blocks.find? (·.label == cfg.frame.pc) = some block)
    (phi : sourceBlockLocals cfg.frame block = .ok vars)
    (endOfBody : block.body[cfg.frame.index]? = none) (term : block.term = .ret e)
    (caller : Silmaril.Machine.BNIL.Frame) (rest : List (Silmaril.Machine.BNIL.Frame × Nat))
    (isReturn : cfg.stack = (caller, dst) :: rest)
    (continuation : CallContinuation blocks first) (saved : List (CallContinuation blocks first))
    (stack : CallStackMatches blocks first start.state base cfg.stack (continuation :: saved))
    (memory : ActivationMemory layout cfg.state.memory start.state)
    (trace : Array (Nat × MemEvent)) (events : ActivationTrace capacity trace start.state)
    (built : (activationTerminator p fn id base (continuation.base + dst) depth ancestors site continuation.label
      cfg.frame.pc (.ret e)).run s = .ok (PUnit.unit, t)) (extension : OutputExtends t body) :
    ∃ fuel out, Steps blocks mod.returnCount start fuel out ∧
      match sourceStep p layout tag cfg with
      | .error _ => ActivationTrap blocks setup layout slots first capacity out
      | .ok (.returned _ _) => False
      | .ok (.next next) =>
        ExprFrameReady blocks setup layout slots first capacity continuation.base next.frame.vars continuation.output out ∧
        CallStackMatches blocks first out.state continuation.base next.stack saved ∧
        ActivationMemory layout next.state.memory out.state ∧ ActivationTrace capacity trace out.state ∧
        ∀ (b : Buffer) (i : Nat), i < first → backingCell out.state b i = backingCell start.state b i := by
  have stackHead : CallStackMatches blocks first start.state base ((caller, dst) :: rest) (continuation :: saved) :=
    isReturn ▸ stack
  cases stackHead with
  | cons firstCaller disjoint dstBound oldLocals outer =>
    have resultFits : continuation.base + dst < slots := by omega
    obtain ⟨fuel, out, ran, result⟩ := veir_activationRet_steps env ready slice fits e valid p fn id depth cfg.frame.pc
      ancestors site continuation.label resultFits built extension continuation.block continuation.mapped continuation.noArgs
    rw [veir_sourceStep_ret p layout tag cfg block vars e found phi endOfBody term, isReturn]
    cases evalResult : eval vars e with
    | error _ =>
      rw [evalResult] at result
      exact ⟨fuel, out, ran, result⟩
    | ok word =>
      rw [evalResult] at result
      obtain ⟨destination, index, fixed, returnedWord, returnedFlag, preserved, other⟩ := result
      have resumed : AtPoint blocks continuation.output out := by
        cases out
        cases destination
        cases index
        exact continuation.point _
      have written : SlotMatches out.state (continuation.base + dst) (some word) := by
        exact ⟨returnedFlag (by omega), fun _ eq => (Option.some.inj eq) ▸ returnedWord⟩
      have callerLocals := oldLocals.updateReturned word dstBound written other
      have prior : CallStackMatches blocks first out.state continuation.base rest saved :=
        outer.ofSlotsBelow (fun b i before => other b i (by omega))
      have keepEvents := events.ofUnchangedBuffers (preserved .trace (by decide) (by decide))
        (other .arena VeIR.traceCountSlot (by omega))
      exact ⟨fuel, out, ran,
        ExprFrameReady.atEmptyEntry resumed continuation.openBlock continuation.pool continuation.firstSlot
          continuation.cacheEmpty fixed callerLocals,
        prior, memory.ofUnchangedBuffers preserved, keepEvents, fun b i below => other b i (by omega)⟩

/-- Execute a tail transfer using its original result slot and return
    continuation. Only the new activation's slots are initialized. -/
theorem veir_tailCall_steps {blocks : Blocks} {setup body : VeIR.Output} {mod : VeIRModule}
    {layout : MemoryLayout} {slots first capacity base result : Nat} {trap : VeIRCore.Block}
    {vars : Array (Option UInt64)} {s t : VeIR.Output} {start : VeIRCore.Frame}
    (env : ExprEnvironment blocks setup body mod layout slots first capacity trap)
    (ready : ExprFrameReady blocks setup layout slots first capacity base vars s start)
    (slice : first ≤ base) (frontier : base + vars.size ≤ s.nextSlot) (slotsFit : body.nextSlot ≤ slots)
    (traceBelow : VeIR.traceCountSlot < first)
    (p : Program) (fn : Function) (id child depth : Nat) (ancestors : List Nat) (site ret : String) (args : List Expr)
    (valid : ∀ e ∈ args, e.validate vars.size = .ok ())
    (paramSlots : ∀ g, p.functions[child]? = some g → ∀ i ∈ g.params, i < g.locals)
    (tag : UInt64) (cfg : SourceConfig) (block : Silmaril.Machine.BNIL.Block)
    (found : cfg.frame.func.blocks.find? (·.label == cfg.frame.pc) = some block)
    (phi : sourceBlockLocals cfg.frame block = .ok vars)
    (endOfBody : block.body[cfg.frame.index]? = none) (term : block.term = .tailCall child args)
    (saved : List (CallContinuation blocks first)) (stack : CallStackMatches blocks first start.state base cfg.stack saved)
    (memory : ActivationMemory layout cfg.state.memory start.state)
    (trace : Array (Nat × MemEvent)) (events : ActivationTrace capacity trace start.state)
    (built : (activationTerminator p fn id base result depth ancestors site ret cfg.frame.pc (.tailCall child args)).run s =
      .ok (PUnit.unit, t)) (extension : OutputExtends t body) :
    ∃ fuel out, Steps blocks mod.returnCount start fuel out ∧
      match sourceStep p layout tag cfg with
      | .error _ => ActivationTrap blocks setup layout slots first capacity out
      | .ok (.returned _ _) => False
      | .ok (.next next) => ∃ (activation : VeIR.Instance) (entryOutput lowered : VeIR.Output),
        (VeIR.lowerActivation p child result ret (id :: ancestors) depth).run s = .ok (activation, lowered) ∧
        ExprFrameReady blocks setup layout slots first capacity activation.base next.frame.vars entryOutput out ∧
        CallStackMatches blocks first out.state activation.base next.stack saved ∧
        ActivationMemory layout next.state.memory out.state ∧ ActivationTrace capacity trace out.state ∧
        (∀ (b : Buffer) (i : Nat), i < first → backingCell out.state b i = backingCell start.state b i) ∧
        first ≤ activation.base ∧ activation.base + activation.locals ≤ slots ∧
        Nonempty (ActivationEntryPlan p child result ret (id :: ancestors) body first activation blocks next.frame
          entryOutput out.block) := by
  obtain ⟨activation, lowered, refs, written, callRun, argsRun, enterRun⟩ :=
    veir_activationTail_emitted p fn id base result depth cfg.frame.pc child ancestors site ret args s t built
  have expanded := veir_lowerActivation_mono p depth child result ret (id :: ancestors) s lowered activation callRun
  let restored := {lowered with point := s.point, localValues := s.localValues}
  have restoredReady := ready.inRestored expanded.1
  obtain ⟨argExt, argOpen⟩ := fListMapM 0 args _ (fWord 0 base) restored _ written (Nat.zero_le _)
    ⟨Nat.zero_le _, restoredReady.openBlock⟩ argsRun
  obtain ⟨enterExt, _⟩ := fEnter 0 activation refs written _ t (Nat.zero_le _) argOpen enterRun
  have writtenExt := enterExt.output.trans extension
  have ext : OutputExtends restored body := argExt.output.trans writtenExt
  have loweredExt : OutputExtends lowered body :=
    ⟨ext.blocks, ext.constants, ext.resumes, ext.nextName, ext.nextSlot⟩
  have disjoint : base + vars.size ≤ activation.base := expanded.2.1.symm ▸ frontier
  have localStart : first ≤ s.nextSlot := by omega
  have callerFit : base + vars.size ≤ slots := by
    have a := expanded.2.2
    have b := loweredExt.nextSlot
    omega
  obtain ⟨argFuel, atEnter, argsRan, argsMemory, _, observation⟩ :=
    veir_callArgs_expression_steps env restoredReady slice callerFit args refs valid argsRun writtenExt
  rw [veir_sourceStep_tailCall p layout tag cfg block vars child args found phi endOfBody term]
  cases evalArgs : args.mapM (eval vars) with
  | error _ =>
    rw [evalArgs] at observation
    exact ⟨argFuel, atEnter, argsRan, observation⟩
  | ok words =>
    rw [evalArgs] at observation
    obtain ⟨atEntry, readArgs⟩ := observation
    obtain ⟨sourceFrame, childOpened, dest, _, out, entryRun, enteredSteps, childReady, _, _, foreign, outside, childPlan⟩ :=
      veir_enterExpanded_steps env.assembly layout slots first capacity p child result depth ret
        (id :: ancestors) activation s lowered written t refs words atEnter callRun loweredExt extension slotsFit
        localStart paramSlots readArgs atEntry.point atEntry.pool atEntry.firstSlot ready.pool ready.firstSlot
        env.constantPrefix atEntry.fixed enterRun
    have savedCallers : CallStackMatches blocks first out activation.base cfg.stack saved :=
      ((stack.weaken (by omega)).ofMemoryEq argsMemory).ofSlotsBelow (fun b i before => outside b i (.inl before))
    have sameBuffers (b : Buffer) (notArena : b ≠ .arena) (notFlags : b ≠ .localInit) :
        out.memory[b]? = start.state.memory[b]? := by rw [foreign b notArena notFlags, argsMemory]
    have reserved (b : Buffer) (i : Nat) (below : i < first) :
        backingCell out b i = backingCell start.state b i := by
      rw [outside b i (.inl (by omega))]
      simp only [backingCell, argsMemory]
    have traceCount : backingCell out .arena VeIR.traceCountSlot = backingCell start.state .arena VeIR.traceCountSlot := by
      rw [outside .arena VeIR.traceCountSlot (.inl (by omega))]
      simp only [backingCell, argsMemory]
    refine ⟨_, ⟨dest, 0, out⟩, argsRan.trans enteredSteps, ?_⟩
    simp only [bind, Except.bind, pure, Except.pure]
    rw [entryRun]
    exact ⟨activation, childOpened, lowered, callRun, childReady, savedCallers,
      memory.ofUnchangedBuffers sameBuffers, events.ofUnchangedBuffers (sameBuffers .trace (by decide) (by decide)) traceCount, reserved, by omega,
      Nat.le_trans expanded.2.2 (Nat.le_trans loweredExt.nextSlot slotsFit), childPlan⟩

/-- Returning with no suspended callers writes the invocation result without
    changing the reserved trace count or the observable byte store. -/
theorem veir_rootReturn_steps {blocks : Blocks} {setup body : VeIR.Output} {mod : VeIRModule}
    {layout : MemoryLayout} {slots first capacity base result : Nat} {trap : VeIRCore.Block}
    {vars : Array (Option UInt64)} {s t : VeIR.Output} {start : VeIRCore.Frame}
    (env : ExprEnvironment blocks setup body mod layout slots first capacity trap)
    (ready : ExprFrameReady blocks setup layout slots first capacity base vars s start)
    (slice : first ≤ base) (fits : base + vars.size ≤ slots)
    (reserved : result < first) (notTrace : result ≠ VeIR.traceCountSlot)
    (e : Expr) (valid : e.validate vars.size = .ok ())
    (p : Program) (fn : Function) (id depth : Nat) (ancestors : List Nat) (site ret : String)
    (tag : UInt64) (cfg : SourceConfig) (block : Silmaril.Machine.BNIL.Block)
    (found : cfg.frame.func.blocks.find? (·.label == cfg.frame.pc) = some block)
    (phi : sourceBlockLocals cfg.frame block = .ok vars)
    (endOfBody : block.body[cfg.frame.index]? = none) (term : block.term = .ret e) (root : cfg.stack = [])
    (memory : ActivationMemory layout cfg.state.memory start.state)
    (trace : Array (Nat × MemEvent)) (events : ActivationTrace capacity trace start.state)
    (built : (activationTerminator p fn id base result depth ancestors site ret cfg.frame.pc (.ret e)).run s =
      .ok (PUnit.unit, t)) (extension : OutputExtends t body)
    (dest : VeIRCore.Block) (mapped : blocks[ret]? = some dest) (noArgs : dest.args = []) :
    ∃ fuel out, Steps blocks mod.returnCount start fuel out ∧
      match sourceStep p layout tag cfg with
      | .error _ => ActivationTrap blocks setup layout slots first capacity out
      | .ok (.next _) => False
      | .ok (.returned word state) => out.block = dest ∧ out.index = 0 ∧
          ActivationFixed setup layout slots first capacity out.state ∧
          backingCell out.state .arena result = some word ∧ ActivationMemory layout state.memory out.state ∧
          ActivationTrace capacity trace out.state ∧
          ∀ (b : Buffer) (i : Nat), i ≠ result → backingCell out.state b i = backingCell start.state b i := by
  have resultFits : result < slots := by omega
  obtain ⟨fuel, out, ran, observed⟩ := veir_activationRet_steps env ready slice fits e valid p fn id depth cfg.frame.pc
    ancestors site ret resultFits built extension dest mapped noArgs
  rw [veir_sourceStep_ret p layout tag cfg block vars e found phi endOfBody term, root]
  cases evalResult : eval vars e with
  | error _ =>
    rw [evalResult] at observed
    exact ⟨fuel, out, ran, observed⟩
  | ok word =>
    rw [evalResult] at observed
    obtain ⟨block, index, fixed, value, _, foreign, other⟩ := observed
    exact ⟨fuel, out, ran, block, index, fixed, value, memory.ofUnchangedBuffers foreign,
      events.ofUnchangedBuffers (foreign .trace (by decide) (by decide)) (other .arena _ (Ne.symm notTrace)), other⟩

/-- The source trap terminator does not evaluate a local or change the stack. -/
theorem veir_sourceStep_explicitTrap (p : Program) (layout : MemoryLayout) (tag : UInt64) (cfg : SourceConfig)
    (block : Silmaril.Machine.BNIL.Block) (vars : Array (Option UInt64))
    (found : cfg.frame.func.blocks.find? (·.label == cfg.frame.pc) = some block)
    (phi : sourceBlockLocals cfg.frame block = .ok vars)
    (endOfBody : block.body[cfg.frame.index]? = none) (term : block.term = .trap) :
    sourceStep p layout tag cfg = .error "explicit trap" := by
  simp only [sourceBlockLocals] at phi
  unfold sourceStep sourceIteration
  dsimp only
  rw [found]
  dsimp only
  split at phi
  · rename_i h
    simp only [h, ite_true, phi, endOfBody, term]
    rfl
  · rename_i h
    simp only [h, endOfBody, term]
    rfl

/-- An emitted explicit trap reaches the application trap block in one step. -/
theorem veir_explicitTrap_steps {setup body : VeIR.Output} {mod : VeIRModule} {blocks : Blocks}
    (assembly : BodyAssembly setup body mod blocks) (s t : VeIR.Output) (start : VeIRCore.Frame)
    (p : Program) (fn : Function) (id base result depth : Nat) (ancestors : List Nat) (site ret : String) (label : Nat)
    (built : (activationTerminator p fn id base result depth ancestors site ret label .trap).run s = .ok (PUnit.unit, t))
    (point : AtPoint blocks s start) (extension : OutputExtends t body)
    (trap : VeIRCore.Block) (mapped : blocks["trap"]? = some trap) (noArgs : trap.args = []) :
    Steps blocks mod.returnCount start 1 ⟨trap, 0, start.state⟩ ∧ AtTrap blocks ⟨trap, 0, start.state⟩ :=
  ⟨veir_branch_steps assembly s t start "trap" trap point extension built mapped noArgs, mapped, rfl⟩

end Silmaril.Proofs.Machine.BNIL.VeIRSound
