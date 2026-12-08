module

public import Silmaril.Proofs.Machine.BNIL.VeIRActivationPositions
import all Silmaril.Proofs.Machine.BNIL.VeIRActivationLowering
import all Silmaril.Proofs.Machine.BNIL.VeIRActivationState
import all Silmaril.Proofs.Machine.BNIL.VeIRExpr

public section

namespace Silmaril.Proofs.Machine.BNIL.VeIRSound

open Silmaril.Machine.BNIL VeIRCore

/-- An activation boundary packages its static cursor and the state it
    describes so that the source-fuel induction can change both. -/
@[expose] def ActivationRelated (p : Program) (calls : List Invocation) (setup body : VeIR.Output) (blocks : Blocks)
    (layout : MemoryLayout) (slots first capacity invocation rootResult : Nat) (rootLabel : String)
    (src : SourceConfig) (target : VeIRCore.Frame) : Prop :=
  ∃ position saved trace vars,
    ActivationStateMatches p calls setup body blocks layout slots first capacity invocation rootResult rootLabel
      src target position saved trace vars

/-- Successful activation steps frame the trap flag and the other invocation
    results, including when the memory runtime updates its own arena cells. -/
@[expose] def ReturnSlotsFramed (first result : Nat) (before after : VeIRCore.State) : Prop :=
  ∀ i, (i = VeIR.trapSlot ∨ VeIR.firstReturnSlot ≤ i) → i < first → i ≠ result →
    backingCell after .arena i = backingCell before .arena i

theorem ReturnSlotsFramed.trans {first result : Nat} {a b c : VeIRCore.State}
    (head : ReturnSlotsFramed first result a b) (tail : ReturnSlotsFramed first result b c) :
    ReturnSlotsFramed first result a c :=
  fun i lo hi other => (tail i lo hi other).trans (head i lo hi other)

/-- Reconstruct the exact source successor after an assignment at the current
    cursor, including normalization of locals at the next instruction. -/
theorem veir_assignmentTransition_steps {calls : List Invocation} {p : Program} {setup body : VeIR.Output} {blocks : Blocks}
    {layout : MemoryLayout} {mod : VeIRModule} {trap : VeIRCore.Block}
    {slots first capacity invocation rootResult : Nat} {rootLabel : String} {tag : UInt64}
    {cfg : SourceConfig} {start : VeIRCore.Frame} {position : ActivationPosition p body blocks first cfg.frame}
    {saved : List (CallContinuation blocks first)} {trace : Array (Nat × MemEvent)} {vars : Array (Option UInt64)}
    (env : ExprEnvironment blocks setup body mod layout slots first capacity trap)
    (before : ActivationStateMatches p calls setup body blocks layout slots first capacity invocation rootResult rootLabel
      cfg start position saved trace vars)
    (dst : Nat) (e : Expr) (statement : position.block.body[cfg.frame.index]? = some (.assign dst e))
    (bound : dst < vars.size) (valid : e.validate vars.size = .ok ())
    (traceBelow : VeIR.traceCountSlot < first) (invocationBelow : VeIR.invocationSlot < first) :
    ∃ fuel out, Steps blocks mod.returnCount start fuel out ∧
      match sourceStep p layout tag cfg with
      | .error _ => ActivationTrap blocks setup layout slots first capacity out
      | .ok (.returned _ _) => False
      | .ok (.next next) => ActivationRelated p calls setup body blocks layout slots first capacity invocation rootResult rootLabel next out ∧
          ReturnSlotsFramed first rootResult start.state out.state := by
  obtain ⟨t, built, cursor, extension, _, _⟩ := position.statementAt _ statement before.ready.openBlock
  have fits : position.instance_.base + vars.size ≤ slots := before.localCount ▸ before.localEnd
  obtain ⟨fuel, out, ran, after⟩ := veir_assignmentStack_steps env before.ready before.localStart fits bound traceBelow
    e valid p position.id position.plan.bodyDepth position.ancestors tag cfg position.block position.lookup before.normalized
    statement saved before.stackSlots before.memory trace before.events built extension
  rw [veir_sourceStep_assign p layout tag cfg position.block vars dst e position.lookup before.normalized statement] at after ⊢
  refine ⟨fuel, out, ran, ?_⟩
  cases result : eval vars e with
  | error _ => rw [result] at after; exact after
  | ok word =>
    rw [result] at after
    obtain ⟨ready, callers, memory, events, reserved⟩ := after
    let nextVars := vars.set! dst (some word)
    let nextFrame : Silmaril.Machine.BNIL.Frame := {cfg.frame with index := cfg.frame.index + 1, vars := nextVars}
    have size : nextVars.size = position.plan.fn.locals := by simp [nextVars, before.localCount]
    let next := position.advance (next := nextFrame) t rfl rfl rfl (size.trans position.localCount.symm) cursor
    have normalized : sourceBlockLocals nextFrame next.block = .ok nextVars := by
      simp [sourceBlockLocals, nextFrame]
    exact ⟨⟨next, saved, trace, nextVars, ⟨normalized, size, ready, before.localStart, before.localEnd,
      before.stackCursors, callers, memory, events, before.sourceEvents, before.traceTags,
      (reserved .arena _ invocationBelow).trans before.invocationCell⟩⟩, fun i _ hi _ => reserved .arena i hi⟩

/-- The active locals lie below the current allocation frontier, including
    after lowering earlier in-block statements that reserve child slices. -/
theorem ActivationPosition.frontier {p : Program} {body : VeIR.Output} {blocks : Blocks} {first : Nat}
    {frame : Silmaril.Machine.BNIL.Frame} (position : ActivationPosition p body blocks first frame) :
    position.instance_.base + position.plan.fn.locals ≤ position.output.nextSlot := by
  have ⟨extension, _⟩ := veir_activationStatements_mono p position.id position.instance_.base position.plan.bodyDepth
    position.ancestors (position.block.body.take frame.index) position.blockPlan.opened _ position.output
    position.blockPlan.openBlock position.cursor
  exact Nat.le_trans position.blockPlan.frontier extension.nextSlot

private theorem ActivationEntryPlan.related {calls : List Invocation}
    {p : Program} {setup body : VeIR.Output} {blocks : Blocks} {layout : MemoryLayout}
    {slots first capacity invocation rootResult id result : Nat} {rootLabel ret : String} {ancestors : List Nat}
    {instance_ : VeIR.Instance} {cfg : SourceConfig} {opened : VeIR.Output} {out : VeIRCore.Frame}
    {saved : List (CallContinuation blocks first)} {trace : Array (Nat × MemEvent)}
    (entry : ActivationEntryPlan p id result ret ancestors body first instance_ blocks cfg.frame opened out.block)
    (validated : p.validate = .ok ())
    (ready : ExprFrameReady blocks setup layout slots first capacity instance_.base cfg.frame.vars opened out)
    (lower : first ≤ instance_.base) (upper : instance_.base + instance_.locals ≤ slots)
    (cursors : ActivationPositions p body blocks first rootResult rootLabel result ret cfg.stack saved)
    (callers : CallStackMatches blocks first out.state instance_.base cfg.stack saved)
    (memory : ActivationMemory layout cfg.state.memory out.state) (events : ActivationTrace capacity trace out.state)
    (sourceEvents : trace.map Prod.snd = cfg.state.trace) (traceTags : IndexedTraceTags calls trace)
    (invocationCell : backingCell out.state .arena VeIR.invocationSlot = some invocation.toUInt64) :
    ActivationRelated p calls setup body blocks layout slots first capacity invocation rootResult rootLabel cfg out := by
  obtain ⟨position, _, resultEq, retEq, _, instanceEq, outputEq, blockEq⟩ := entry.position entry.lookupFirst
  have count : cfg.frame.vars.size = position.plan.fn.locals := position.localCount
  have sameLocals : position.plan.fn.locals = instance_.locals := by
    rw [← count, entry.localCount, ← entry.activation.localCount]
  refine ⟨position, saved, trace, cfg.frame.vars, ⟨?_, count, ?_, ?_, ?_, ?_, ?_, memory, events, sourceEvents, traceTags, invocationCell⟩⟩
  · rw [blockEq]
    exact entry.normalizedLocals validated
  · simpa only [instanceEq, outputEq] using ready
  · simpa only [instanceEq] using lower
  · simpa only [instanceEq, sameLocals] using upper
  · simpa only [resultEq, retEq] using cursors
  · simpa only [instanceEq] using callers

/-- Enter the actual emitted direct callee and save the caller cursor that
    resumes at the instruction after the call. -/
theorem veir_directCallTransition_steps {calls : List Invocation} {p : Program} {setup body : VeIR.Output} {blocks : Blocks}
    {layout : MemoryLayout} {mod : VeIRModule} {trap : VeIRCore.Block}
    {slots first capacity invocation rootResult : Nat} {rootLabel : String} {tag : UInt64}
    {cfg : SourceConfig} {start : VeIRCore.Frame} {position : ActivationPosition p body blocks first cfg.frame}
    {saved : List (CallContinuation blocks first)} {trace : Array (Nat × MemEvent)} {vars : Array (Option UInt64)}
    (env : ExprEnvironment blocks setup body mod layout slots first capacity trap)
    (before : ActivationStateMatches p calls setup body blocks layout slots first capacity invocation rootResult rootLabel
      cfg start position saved trace vars)
    (dst callee : Nat) (args : List Expr) (statement : position.block.body[cfg.frame.index]? = some (.call dst callee args))
    (bound : dst < vars.size) (valid : ∀ e ∈ args, e.validate vars.size = .ok ())
    (validated : p.validate = .ok ()) (slotsFit : body.nextSlot ≤ slots)
    (traceBelow : VeIR.traceCountSlot < first) (invocationBelow : VeIR.invocationSlot < first) :
    ∃ fuel out, Steps blocks mod.returnCount start fuel out ∧
      match sourceStep p layout tag cfg with
      | .error _ => ActivationTrap blocks setup layout slots first capacity out
      | .ok (.returned _ _) => False
      | .ok (.next next) => ActivationRelated p calls setup body blocks layout slots first capacity invocation rootResult rootLabel next out ∧
          ReturnSlotsFramed first rootResult start.state out.state := by
  obtain ⟨t, built, cursor, extension, _, _⟩ := position.statementAt _ statement before.ready.openBlock
  have frontier : position.instance_.base + vars.size ≤ position.output.nextSlot := before.localCount ▸ position.frontier
  have params (fn : Function) (found : p.functions[callee]? = some fn) : ∀ i ∈ fn.params, i < fn.locals :=
    (veir_program_validated p validated fn (Array.mem_iff_getElem.mpr ⟨callee, (Array.getElem?_eq_some_iff.mp found).1, (Array.getElem?_eq_some_iff.mp found).2⟩)).1.parameterSlots
  obtain ⟨fuel, out, ran, after⟩ := veir_directCall_steps env before.ready before.localStart frontier slotsFit bound traceBelow
    p position.id callee position.plan.bodyDepth position.ancestors args valid params tag cfg position.block
    position.lookup before.normalized statement saved before.stackSlots before.memory trace before.events built extension
  rw [veir_sourceStep_call p layout tag cfg position.block vars dst callee args position.lookup before.normalized statement] at after ⊢
  refine ⟨fuel, out, ran, ?_⟩
  cases evaluated : args.mapM (eval vars) with
  | error _ => rw [evaluated] at after; exact after
  | ok words =>
    cases entered : Silmaril.Machine.BNIL.entry p callee words with
    | error _ => simp only [evaluated, bind, Except.bind, entered] at after ⊢; exact after
    | ok child =>
      simp only [evaluated, bind, Except.bind, entered, pure, Except.pure] at after ⊢
      obtain ⟨activation, opened, named, lowered, continuation, _, baseEq, outputEq,
        ready, stack, memory, events, reserved, lower, upper, ⟨childEntry⟩⟩ := after
      let caller : Silmaril.Machine.BNIL.Frame := {cfg.frame with index := cfg.frame.index + 1, vars := vars}
      let savedPos := position.advance (next := caller) t rfl rfl rfl (before.localCount.trans position.localCount.symm) cursor
      refine ⟨childEntry.related validated ready lower upper ?_ stack memory events before.sourceEvents before.traceTags
        ((reserved .arena _ invocationBelow).trans before.invocationCell), fun i _ hi _ => reserved .arena i hi⟩
      have cursors := ActivationPositions.cons (dst := dst) (continuation := continuation) savedPos
        baseEq.symm outputEq.symm (by change cfg.frame.index + 1 ≠ 0; omega) before.stackCursors
      simpa only [baseEq] using cursors

/-- Enter a tail callee while retaining the caller stack and original return
    destination. -/
theorem veir_tailCallTransition_steps {calls : List Invocation} {p : Program} {setup body : VeIR.Output} {blocks : Blocks}
    {layout : MemoryLayout} {mod : VeIRModule} {trap : VeIRCore.Block}
    {slots first capacity invocation rootResult : Nat} {rootLabel : String} {tag : UInt64}
    {cfg : SourceConfig} {start : VeIRCore.Frame} {position : ActivationPosition p body blocks first cfg.frame}
    {saved : List (CallContinuation blocks first)} {trace : Array (Nat × MemEvent)} {vars : Array (Option UInt64)}
    (env : ExprEnvironment blocks setup body mod layout slots first capacity trap)
    (before : ActivationStateMatches p calls setup body blocks layout slots first capacity invocation rootResult rootLabel
      cfg start position saved trace vars)
    (callee : Nat) (args : List Expr) (last : position.block.body[cfg.frame.index]? = none)
    (term : position.block.term = .tailCall callee args)
    (valid : ∀ e ∈ args, e.validate vars.size = .ok ()) (validated : p.validate = .ok ())
    (slotsFit : body.nextSlot ≤ slots) (traceBelow : VeIR.traceCountSlot < first)
    (invocationBelow : VeIR.invocationSlot < first) :
    ∃ fuel out, Steps blocks mod.returnCount start fuel out ∧
      match sourceStep p layout tag cfg with
      | .error _ => ActivationTrap blocks setup layout slots first capacity out
      | .ok (.returned _ _) => False
      | .ok (.next next) => ActivationRelated p calls setup body blocks layout slots first capacity invocation rootResult rootLabel next out ∧
          ReturnSlotsFramed first rootResult start.state out.state := by
  have built := position.terminatorAt last
  have pcEq : position.block.label = cfg.frame.pc :=
    beq_iff_eq.mp (Array.find?_eq_some_iff_getElem.mp position.lookup).1
  rw [term, pcEq] at built
  have frontier : position.instance_.base + vars.size ≤ position.output.nextSlot := before.localCount ▸ position.frontier
  have params (fn : Function) (found : p.functions[callee]? = some fn) : ∀ i ∈ fn.params, i < fn.locals :=
    (veir_program_validated p validated fn (Array.mem_iff_getElem.mpr ⟨callee, (Array.getElem?_eq_some_iff.mp found).1, (Array.getElem?_eq_some_iff.mp found).2⟩)).1.parameterSlots
  obtain ⟨fuel, out, ran, after⟩ := veir_tailCall_steps env before.ready before.localStart frontier slotsFit traceBelow
    p position.plan.fn position.id callee position.plan.bodyDepth position.ancestors position.plan.site position.ret args valid params
    tag cfg position.block position.lookup before.normalized last term saved before.stackSlots before.memory trace before.events
    built position.blockPlan.afterExt
  rw [veir_sourceStep_tailCall p layout tag cfg position.block vars callee args position.lookup before.normalized last term] at after ⊢
  refine ⟨fuel, out, ran, ?_⟩
  cases evaluated : args.mapM (eval vars) with
  | error _ => rw [evaluated] at after; exact after
  | ok words =>
    cases entered : Silmaril.Machine.BNIL.entry p callee words with
    | error _ => simp only [evaluated, bind, Except.bind, entered] at after ⊢; exact after
    | ok child =>
      simp only [evaluated, bind, Except.bind, entered, pure, Except.pure] at after ⊢
      obtain ⟨activation, opened, lowered, _, ready, stack, memory, events, reserved, lower, upper, ⟨childEntry⟩⟩ := after
      exact ⟨childEntry.related validated ready lower upper before.stackCursors stack memory events before.sourceEvents before.traceTags
        ((reserved .arena _ invocationBelow).trans before.invocationCell), fun i _ hi _ => reserved .arena i hi⟩

/-- Returning updates the suspended frame's local array without changing its
    function, program counter, or static instruction cursor. -/
def ActivationPosition.replaceLocals {p : Program} {body : VeIR.Output} {blocks : Blocks} {first : Nat}
    {frame : Silmaril.Machine.BNIL.Frame} (position : ActivationPosition p body blocks first frame)
    (vars : Array (Option UInt64)) (size : vars.size = frame.vars.size) :
    ActivationPosition p body blocks first {frame with vars} where
  id := position.id
  result := position.result
  ret := position.ret
  ancestors := position.ancestors
  instance_ := position.instance_
  plan := position.plan
  block := position.block
  blockPlan := position.blockPlan
  output := position.output
  func := position.func
  lookup := position.lookup
  localCount := size.trans position.localCount
  cursor := position.cursor

private theorem ActivationPositions.root {p : Program} {body : VeIR.Output} {blocks : Blocks} {first rootResult result : Nat}
    {rootLabel ret : String} {saved : List (CallContinuation blocks first)}
    (cursors : ActivationPositions p body blocks first rootResult rootLabel result ret [] saved) :
    result = rootResult ∧ ret = rootLabel := by
  cases cursors
  exact ⟨rfl, rfl⟩

private theorem ActivationPositions.top {p : Program} {body : VeIR.Output} {blocks : Blocks} {first rootResult result dst : Nat}
    {rootLabel ret : String} {caller : Silmaril.Machine.BNIL.Frame} {rest : List (Silmaril.Machine.BNIL.Frame × Nat)}
    {saved : List (CallContinuation blocks first)}
    (cursors : ActivationPositions p body blocks first rootResult rootLabel result ret ((caller, dst) :: rest) saved) :
    ∃ (pos : ActivationPosition p body blocks first caller) (continuation : CallContinuation blocks first)
      (tail : List (CallContinuation blocks first)),
      saved = continuation :: tail ∧ result = continuation.base + dst ∧ ret = continuation.label ∧
      pos.instance_.base = continuation.base ∧ pos.output = continuation.output ∧ caller.index ≠ 0 ∧
      ActivationPositions p body blocks first rootResult rootLabel pos.result pos.ret rest tail := by
  cases cursors with
  | cons callerPos base output resumed tail => exact ⟨callerPos, _, _, rfl, rfl, rfl, base, output, resumed, tail⟩

private theorem CallStackMatches.topBounds {blocks : Blocks} {first base dst : Nat} {state : VeIRCore.State}
    {caller : Silmaril.Machine.BNIL.Frame} {rest : List (Silmaril.Machine.BNIL.Frame × Nat)}
    {continuation : CallContinuation blocks first} {tail : List (CallContinuation blocks first)}
    (callers : CallStackMatches blocks first state base ((caller, dst) :: rest) (continuation :: tail)) :
    first ≤ continuation.base ∧ continuation.base + caller.vars.size ≤ base := by
  cases callers with
  | cons lower upper _ _ _ => exact ⟨lower, upper⟩

/-- A completed root activation reaches the designated continuation with
    the result, byte memory and ordered trace of the source execution. -/
structure ActivationReturned (calls : List Invocation) (setup : VeIR.Output) (blocks : Blocks) (layout : MemoryLayout)
    (slots first capacity rootResult : Nat) (rootLabel : String)
    (word : UInt64) (state : Silmaril.Machine.BNIL.State) (out : VeIRCore.Frame) : Prop where
  block : blocks[rootLabel]? = some out.block
  index : out.index = 0
  fixed : ActivationFixed setup layout slots first capacity out.state
  value : backingCell out.state .arena rootResult = some word
  memory : ActivationMemory layout state.memory out.state
  events : ∃ trace, trace.map Prod.snd = state.trace ∧ ActivationTrace capacity trace out.state ∧ IndexedTraceTags calls trace

/-- Simulate a return at a concrete source cursor. A root return is observed
    at its invocation continuation. A nested return pops the exact caller
    cursor and restores its defined locals plus the callee's result. -/
theorem veir_returnTransition_steps {calls : List Invocation} {p : Program} {setup body : VeIR.Output} {blocks : Blocks}
    {layout : MemoryLayout} {mod : VeIRModule} {trap : VeIRCore.Block}
    {slots first capacity invocation rootResult : Nat} {rootLabel : String} {tag : UInt64}
    {cfg : SourceConfig} {start : VeIRCore.Frame} {position : ActivationPosition p body blocks first cfg.frame}
    {saved : List (CallContinuation blocks first)} {trace : Array (Nat × MemEvent)} {vars : Array (Option UInt64)}
    (env : ExprEnvironment blocks setup body mod layout slots first capacity trap)
    (before : ActivationStateMatches p calls setup body blocks layout slots first capacity invocation rootResult rootLabel
      cfg start position saved trace vars)
    (e : Expr) (last : position.block.body[cfg.frame.index]? = none) (term : position.block.term = .ret e)
    (valid : e.validate vars.size = .ok ()) (traceBelow : VeIR.traceCountSlot < first)
    (invocationBelow : VeIR.invocationSlot < first) (rootReserved : rootResult < first)
    (rootNotTrace : rootResult ≠ VeIR.traceCountSlot)
    (dest : VeIRCore.Block) (mapped : blocks[rootLabel]? = some dest) (noArgs : dest.args = []) :
    ∃ fuel out, Steps blocks mod.returnCount start fuel out ∧
      match sourceStep p layout tag cfg with
      | .error _ => ActivationTrap blocks setup layout slots first capacity out
      | .ok (.returned word state) => ActivationReturned calls setup blocks layout slots first capacity rootResult rootLabel word state out ∧
          ReturnSlotsFramed first rootResult start.state out.state
      | .ok (.next next) => ActivationRelated p calls setup body blocks layout slots first capacity invocation rootResult rootLabel next out ∧
          ReturnSlotsFramed first rootResult start.state out.state := by
  have built := position.terminatorAt last
  have pcEq : position.block.label = cfg.frame.pc :=
    beq_iff_eq.mp (Array.find?_eq_some_iff_getElem.mp position.lookup).1
  rw [term, pcEq] at built
  have fits : position.instance_.base + vars.size ≤ slots := before.localCount ▸ before.localEnd
  cases stackEq : cfg.stack with
  | nil =>
    have cursors := stackEq ▸ before.stackCursors
    obtain ⟨resultEq, retEq⟩ := cursors.root
    have rootTerm : (activationTerminator p position.plan.fn position.id position.instance_.base rootResult
        position.plan.bodyDepth position.ancestors position.plan.site rootLabel cfg.frame.pc (.ret e)).run position.output =
        .ok (PUnit.unit, position.blockPlan.after) := by
      simpa only [resultEq, retEq] using built
    obtain ⟨fuel, out, ran, after⟩ := veir_rootReturn_steps env before.ready before.localStart fits rootReserved rootNotTrace
      e valid p position.plan.fn position.id position.plan.bodyDepth position.ancestors position.plan.site rootLabel tag cfg
      position.block position.lookup before.normalized last term stackEq before.memory trace before.events rootTerm
      position.blockPlan.afterExt dest mapped noArgs
    rw [veir_sourceStep_ret p layout tag cfg position.block vars e position.lookup before.normalized last term, stackEq] at after ⊢
    refine ⟨fuel, out, ran, ?_⟩
    cases value : eval vars e with
    | error _ => rw [value] at after; exact after
    | ok word =>
      rw [value] at after
      obtain ⟨label, index, fixed, read, memory, events, other⟩ := after
      exact ⟨⟨label.symm ▸ mapped, index, fixed, read, memory, trace, before.sourceEvents, events, before.traceTags⟩,
        fun i _ _ distinct => other .arena i distinct⟩
  | cons head rest =>
    obtain ⟨caller, dst⟩ := head
    have cursors := stackEq ▸ before.stackCursors
    obtain ⟨callerPos, continuation, tail, savedEq, resultEq, retEq, sliceEq, outputEq, callerIndex, tailCursors⟩ := cursors.top
    have callerTerm : (activationTerminator p position.plan.fn position.id position.instance_.base (continuation.base + dst)
        position.plan.bodyDepth position.ancestors position.plan.site continuation.label cfg.frame.pc (.ret e)).run position.output =
        .ok (PUnit.unit, position.blockPlan.after) := by
      simpa only [resultEq, retEq] using built
    have callers := savedEq ▸ before.stackSlots
    have callerSlots := (stackEq ▸ callers).topBounds
    obtain ⟨fuel, out, ran, after⟩ := veir_returnToCaller_steps env before.ready before.localStart fits traceBelow e valid
      p position.plan.fn position.id position.plan.bodyDepth position.ancestors position.plan.site tag cfg position.block
      position.lookup before.normalized last term caller rest stackEq continuation tail callers before.memory trace before.events
      callerTerm position.blockPlan.afterExt
    rw [veir_sourceStep_ret p layout tag cfg position.block vars e position.lookup before.normalized last term, stackEq] at after ⊢
    refine ⟨fuel, out, ran, ?_⟩
    cases value : eval vars e with
    | error _ => rw [value] at after; exact after
    | ok word =>
      rw [value] at after
      obtain ⟨ready, callStack, memory, events, reserved⟩ := after
      let nextVars := caller.vars.set! dst (some word)
      let nextPos := callerPos.replaceLocals nextVars (by simp [nextVars])
      have normalized : sourceBlockLocals {caller with vars := nextVars} nextPos.block = .ok nextVars := by
        simp [sourceBlockLocals, callerIndex]
      have nextCount : nextVars.size = nextPos.plan.fn.locals := nextPos.localCount
      have callerFit : nextPos.instance_.base + nextPos.plan.fn.locals ≤ slots := by
        have lower := callerSlots.2
        rw [← sliceEq, callerPos.localCount] at lower
        exact Nat.le_trans lower (by have := before.localEnd; omega)
      refine ⟨⟨nextPos, tail, trace, nextVars, ⟨normalized, nextCount, ?_, ?_, callerFit, tailCursors,
        ?_, memory, events, before.sourceEvents, before.traceTags, (reserved .arena _ invocationBelow).trans before.invocationCell⟩⟩,
        fun i _ hi _ => reserved .arena i hi⟩
      · simpa only [nextPos, ActivationPosition.replaceLocals, sliceEq, outputEq] using ready
      · simpa only [nextPos, ActivationPosition.replaceLocals, sliceEq] using callerSlots.1
      · simpa only [nextPos, ActivationPosition.replaceLocals, sliceEq] using callStack

/-- The actual explicit-trap terminator takes one target step to the trap
    block and reports the corresponding source semantic error. -/
theorem veir_explicitTrapTransition_steps {calls : List Invocation} {p : Program} {setup body : VeIR.Output} {blocks : Blocks}
    {layout : MemoryLayout} {mod : VeIRModule} {trap : VeIRCore.Block}
    {slots first capacity invocation rootResult : Nat} {rootLabel : String} {tag : UInt64}
    {cfg : SourceConfig} {start : VeIRCore.Frame} {position : ActivationPosition p body blocks first cfg.frame}
    {saved : List (CallContinuation blocks first)} {trace : Array (Nat × MemEvent)} {vars : Array (Option UInt64)}
    (env : ExprEnvironment blocks setup body mod layout slots first capacity trap)
    (before : ActivationStateMatches p calls setup body blocks layout slots first capacity invocation rootResult rootLabel
      cfg start position saved trace vars)
    (last : position.block.body[cfg.frame.index]? = none) (term : position.block.term = .trap) :
    sourceStep p layout tag cfg = .error "explicit trap" ∧
      Steps blocks mod.returnCount start 1 ⟨trap, 0, start.state⟩ ∧ ActivationTrap blocks setup layout slots first capacity ⟨trap, 0, start.state⟩ := by
  have built := position.terminatorAt last
  rw [term] at built
  refine ⟨veir_sourceStep_explicitTrap p layout tag cfg position.block vars position.lookup before.normalized last term, ?_⟩
  obtain ⟨steps, stopped⟩ := veir_explicitTrap_steps env.assembly position.output position.blockPlan.after start p position.plan.fn position.id
      position.instance_.base position.result position.plan.bodyDepth position.ancestors position.plan.site position.ret
      position.block.label built before.ready.point position.blockPlan.afterExt trap env.trapBlock env.trapArgs
  exact ⟨steps, stopped, before.ready.fixed⟩

end Silmaril.Proofs.Machine.BNIL.VeIRSound
