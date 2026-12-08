module

public import Silmaril.Proofs.Machine.BNIL.VeIRActivationPositions
public import Silmaril.Proofs.Machine.BNIL.VeIRActivationMemoryStack
public import Silmaril.Proofs.Machine.BNIL.VeIRActivationTransitions
import all Silmaril.Proofs.Machine.BNIL.VeIRActivationState

public section

namespace Silmaril.Proofs.Machine.BNIL.VeIRSound

open Silmaril.Machine.BNIL VeIRCore

/-- Continuation or clean trap for a concrete memory operation. -/
@[expose] def MemoryStepOutcome (p : Program) (calls : List Invocation) (setup body : VeIR.Output) (blocks : Blocks)
    (layout : MemoryLayout) (slots first capacity rootResult invocation : Nat) (rootLabel : String)
    (saved : List (CallContinuation blocks first)) (start out : VeIRCore.Frame) (stepped : Option SourceStep) : Prop :=
    match stepped with
    | none => ActivationTrap blocks setup layout slots first capacity out
    | some (.returned _ _) => False
    | some (.next next) => if next.state.trace.size ≤ capacity then
        ∃ nextPos nextTrace nextVars,
          ActivationStateMatches p calls setup body blocks layout slots first capacity invocation rootResult rootLabel
            next out nextPos saved nextTrace nextVars ∧ ReturnSlotsFramed first rootResult start.state out.state
      else ActivationTrap blocks setup layout slots first capacity out

/-- The source step after a successful access has a successor at the next
    instruction in the same activation. Reconstruct the full match using
    the emitted continuation cursor and the runtime's preserved cells. -/
theorem veir_accessStep_matched {calls : List Invocation} {p : Program} {setup body : VeIR.Output} {blocks : Blocks} {layout : MemoryLayout}
    {slots first capacity rootResult invocation : Nat} {rootLabel : String} {cfg : SourceConfig}
    {start out : VeIRCore.Frame} {position : ActivationPosition p body blocks first cfg.frame}
    {saved : List (CallContinuation blocks first)} {trace : Array (Nat × MemEvent)}
    {vars : Array (Option UInt64)} {dst : Option Nat} {t : VeIR.Output} {stepped : Option SourceStep}
    (before : ActivationStateMatches p calls setup body blocks layout slots first capacity invocation rootResult rootLabel
      cfg start position saved trace vars)
    (cursor : ActivationCursor p position.id position.instance_.base position.plan.bodyDepth position.ancestors
      position.block (cfg.frame.index + 1) position.blockPlan.opened t)
    (effect : Except String (UInt64 × Silmaril.Machine.BNIL.State))
    (source : stepped = (effect.map (afterSourceAccess cfg vars dst)).toOption)
    (observed : AccessStepMatches calls blocks setup layout slots first capacity position.instance_.base invocation dst
      t start out cfg stepped)
    (reserved : VeIR.memoryResultSlot < first) :
    MemoryStepOutcome p calls setup body blocks layout slots first capacity rootResult invocation rootLabel saved start out stepped := by
  subst stepped
  have after := observed.withCallers before.stackSlots reserved
  cases effect with
  | error _ => exact after
  | ok res =>
    obtain ⟨word, state⟩ := res
    let nextVars := dst.elim vars (fun i => vars.set! i (some word))
    let nextFrame : Silmaril.Machine.BNIL.Frame := {cfg.frame with index := cfg.frame.index + 1, vars := nextVars}
    let next : SourceConfig := ⟨nextFrame, cfg.stack, state⟩
    change (if state.trace.size ≤ capacity then _ else ActivationTrap blocks setup layout slots first capacity out)
    by_cases fits : state.trace.size ≤ capacity
    · simp only [ite_eq_left fits]
      change (if state.trace.size ≤ capacity then
        ExprFrameReady blocks setup layout slots first capacity position.instance_.base nextVars t out ∧
        AccessMatches calls layout capacity invocation state out.state ∧
        CallStackMatches blocks first out.state position.instance_.base cfg.stack saved else _) at after
      rw [ite_eq_left fits] at after
      obtain ⟨ready, agreement, savedCallers⟩ := after
      have size : nextVars.size = position.plan.fn.locals := by cases dst <;> simp [nextVars, before.localCount]
      let nextPos : ActivationPosition p body blocks first nextFrame :=
        position.advance t rfl rfl rfl (size.trans position.localCount.symm) cursor
      have normalized : sourceBlockLocals nextFrame nextPos.block = .ok nextVars := by
        simp [sourceBlockLocals, nextFrame]
      obtain ⟨events, tagged, traceMatch, tags⟩ := agreement.trace
      refine ⟨nextPos, events, nextVars, ⟨normalized, size, ready, before.localStart, before.localEnd,
        before.stackCursors, savedCallers, agreement.memory, traceMatch, tagged, tags, agreement.invocationSlot⟩, ?_⟩
      change (if state.trace.size ≤ capacity then _ else ActivationTrap blocks setup layout slots first capacity out) at observed
      rw [ite_eq_left fits] at observed
      intro i lo hi _
      have traceBelow : VeIR.traceCountSlot < VeIR.firstReturnSlot := by decide
      have resultBelow : VeIR.memoryResultSlot < VeIR.firstReturnSlot := by decide
      have localStart := before.localStart
      have notCount : i ≠ VeIR.traceCountSlot := by
        rcases lo with rfl | lo
        · decide
        · omega
      have notResult : i ≠ VeIR.memoryResultSlot := by
        rcases lo with rfl | lo
        · decide
        · omega
      apply observed.2.2.2.arena i notCount notResult
      cases dst with
      | none => simp
      | some j => simp only [Option.map_some, ne_eq, Option.some.injEq]; omega
    · change (if state.trace.size ≤ capacity then _ else ActivationTrap blocks setup layout slots first capacity out) at after
      simpa only [ite_eq_right fits] using after

private theorem memoryStatementChecked {p : Program} {body : VeIR.Output} {blocks : Blocks} {first : Nat}
    {frame : Silmaril.Machine.BNIL.Frame} (position : ActivationPosition p body blocks first frame)
    (valid : p.validate = .ok ()) (stmt : Stmt) (found : position.block.body[frame.index]? = some stmt) :
    StatementValidated p position.plan.fn.locals stmt := by
  have fnMember : position.plan.fn ∈ p.functions := Array.mem_iff_getElem.mpr
    ⟨position.id, (Array.getElem?_eq_some_iff.mp position.plan.sourceFunction).1,
      (Array.getElem?_eq_some_iff.mp position.plan.sourceFunction).2⟩
  have source : position.plan.fn.blocks.find? (·.label == frame.pc) = some position.block :=
    position.func ▸ position.lookup
  have blockMember : position.block ∈ position.plan.fn.blocks := by
    obtain ⟨_, i, bound, atIndex, _⟩ := Array.find?_eq_some_iff_getElem.mp source
    exact Array.mem_iff_getElem.mpr ⟨i, bound, atIndex⟩
  have stmtMember := List.mem_iff_getElem.mpr
    ⟨frame.index, (List.getElem?_eq_some_iff.mp found).1, (List.getElem?_eq_some_iff.mp found).2⟩
  exact ((veir_program_validated p valid position.plan.fn fnMember).2 _ blockMember).statements _ stmtMember

/-- A load at a matched source position executes the exact compiled code,
    including the operand read, the abstract runtime, and the result copy. -/
theorem veir_activationLoad_at {calls : List Invocation} {p : Program} {setup body : VeIR.Output} {blocks : Blocks} {layout : MemoryLayout}
    {mod : VeIRModule} {trap : VeIRCore.Block}
    {slots first capacity rootResult invocation : Nat} {rootLabel : String} {cfg : SourceConfig}
    {start : VeIRCore.Frame} {position : ActivationPosition p body blocks first cfg.frame}
    {saved : List (CallContinuation blocks first)} {trace : Array (Nat × MemEvent)} {vars : Array (Option UInt64)}
    (env : ExprEnvironment blocks setup body mod layout slots first capacity trap)
    (runtime : AccessRuntimeAvailable blocks setup layout mod.returnCount slots first capacity body.resumes)
    (before : ActivationStateMatches p calls setup body blocks layout slots first capacity invocation rootResult rootLabel
      cfg start position saved trace vars) (tag : UInt64) (tagAt : InvocationTag calls invocation tag) (verified : p.validate = .ok ())
    (reserved : VeIR.memoryResultSlot < first)
    (dst width : Nat) (endian : Endian) (addr : Expr)
    (found : position.block.body[cfg.frame.index]? = some (.load dst width endian addr)) :
    ∃ fuel out, Steps blocks mod.returnCount start fuel out ∧
      MemoryStepOutcome p calls setup body blocks layout slots first capacity rootResult invocation rootLabel saved start out
        (sourceStep p layout tag cfg).toOption := by
  have checked := memoryStatementChecked position verified _ found
  change dst < _ ∧ addr.validate _ = .ok () ∧ addr.width = 64 ∧ 0 < width ∧ width ≤ 8 at checked
  rw [← before.localCount] at checked
  obtain ⟨bound, addrValid, _, pos, max⟩ := checked
  obtain ⟨t, code, cursor, extension, _, _⟩ := position.statementAt _ found before.ready.openBlock
  have fits := before.localCount.symm ▸ before.localEnd
  have agreement : AccessMatches calls layout capacity invocation cfg.state start.state :=
    ⟨before.memory, ⟨trace, before.sourceEvents, before.events, before.traceTags⟩, before.invocationCell⟩
  obtain ⟨fuel, out, executed, observed⟩ := veir_activationLoad_steps env runtime before.ready before.localStart
    fits reserved dst width endian addr bound pos max addrValid p position.id position.plan.bodyDepth
    position.ancestors tag tagAt cfg position.block position.lookup before.normalized found agreement code extension
  have source := veir_sourceStep_load p layout tag cfg position.block vars dst width endian addr position.lookup
    before.normalized found
  exact ⟨fuel, out, executed, veir_accessStep_matched before cursor _ (congrArg Except.toOption source) observed reserved⟩

/-- A store at a matched source position preserves caller locals and
    advances the frame through the runtime's exact resume continuation. -/
theorem veir_activationStore_at {calls : List Invocation} {p : Program} {setup body : VeIR.Output} {blocks : Blocks} {layout : MemoryLayout}
    {mod : VeIRModule} {trap : VeIRCore.Block}
    {slots first capacity rootResult invocation : Nat} {rootLabel : String} {cfg : SourceConfig}
    {start : VeIRCore.Frame} {position : ActivationPosition p body blocks first cfg.frame}
    {saved : List (CallContinuation blocks first)} {trace : Array (Nat × MemEvent)} {vars : Array (Option UInt64)}
    (env : ExprEnvironment blocks setup body mod layout slots first capacity trap)
    (runtime : AccessRuntimeAvailable blocks setup layout mod.returnCount slots first capacity body.resumes)
    (before : ActivationStateMatches p calls setup body blocks layout slots first capacity invocation rootResult rootLabel
      cfg start position saved trace vars) (tag : UInt64) (tagAt : InvocationTag calls invocation tag) (verified : p.validate = .ok ())
    (reserved : VeIR.memoryResultSlot < first)
    (width : Nat) (endian : Endian) (addr value : Expr)
    (found : position.block.body[cfg.frame.index]? = some (.store width endian addr value)) :
    ∃ fuel out, Steps blocks mod.returnCount start fuel out ∧
      MemoryStepOutcome p calls setup body blocks layout slots first capacity rootResult invocation rootLabel saved start out
        (sourceStep p layout tag cfg).toOption := by
  have checked := memoryStatementChecked position verified _ found
  change addr.validate _ = .ok () ∧ addr.width = 64 ∧ 0 < width ∧ width ≤ 8 ∧
    value.validate _ = .ok () ∧ value.width = 8 * width at checked
  rw [← before.localCount] at checked
  obtain ⟨addrValid, _, pos, max, valueValid, valueWidth⟩ := checked
  obtain ⟨t, code, cursor, extension, _, _⟩ := position.statementAt _ found before.ready.openBlock
  have fits := before.localCount.symm ▸ before.localEnd
  have agreement : AccessMatches calls layout capacity invocation cfg.state start.state :=
    ⟨before.memory, ⟨trace, before.sourceEvents, before.events, before.traceTags⟩, before.invocationCell⟩
  obtain ⟨fuel, out, executed, observed⟩ := veir_activationStore_steps env runtime before.ready before.localStart
    fits reserved width endian addr value pos max addrValid valueValid valueWidth p position.id position.plan.bodyDepth
    position.ancestors tag tagAt cfg position.block position.lookup before.normalized found agreement code extension
  have source := veir_sourceStep_store p layout tag cfg position.block vars width endian addr value position.lookup
    before.normalized found
  exact ⟨fuel, out, executed, veir_accessStep_matched before cursor _ source observed reserved⟩

end Silmaril.Proofs.Machine.BNIL.VeIRSound
