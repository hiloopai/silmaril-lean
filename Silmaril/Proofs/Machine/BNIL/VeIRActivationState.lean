module

public import Silmaril.Proofs.Machine.BNIL.VeIRActivationControl
import all Silmaril.Proofs.Machine.BNIL.VeIRActivationControl
import all Silmaril.Proofs.Machine.BNIL.VeIRActivationLowering
import all Silmaril.Proofs.Machine.BNIL.VeIRExpr

public section

namespace Silmaril.Proofs.Machine.BNIL.VeIRSound

open Silmaril.Machine.BNIL VeIRCore

/-- The source program counter and instruction index select the exact
    emitted prefix of its active, statically expanded function. -/
structure ActivationPosition (p : Program) (body : VeIR.Output) (blocks : Blocks) (first : Nat)
    (frame : Silmaril.Machine.BNIL.Frame) where
  id : Nat
  result : Nat
  ret : String
  ancestors : List Nat
  instance_ : VeIR.Instance
  plan : ActivationPlan p id result ret ancestors body first instance_
  block : Silmaril.Machine.BNIL.Block
  blockPlan : ActivationBlockPlan plan blocks block
  output : VeIR.Output
  func : frame.func = plan.fn
  lookup : frame.func.blocks.find? (·.label == frame.pc) = some block
  localCount : frame.vars.size = plan.fn.locals
  cursor : ActivationCursor p id instance_.base plan.bodyDepth ancestors block frame.index blockPlan.opened output

/-- Static continuations for suspended callers retain their source cursors.
    The active return slot and label identify either the top continuation
    or the outer invocation's result and continuation. -/
inductive ActivationPositions (p : Program) (body : VeIR.Output) (blocks : Blocks) (first rootResult : Nat)
    (rootLabel : String) : Nat → String → List (Silmaril.Machine.BNIL.Frame × Nat) →
    List (CallContinuation blocks first) → Prop where
  | nil : ActivationPositions p body blocks first rootResult rootLabel rootResult rootLabel [] []
  | cons {caller : Silmaril.Machine.BNIL.Frame} {dst : Nat} {src : List (Silmaril.Machine.BNIL.Frame × Nat)}
      {continuation : CallContinuation blocks first} {saved : List (CallContinuation blocks first)}
      (position : ActivationPosition p body blocks first caller)
      (slice : position.instance_.base = continuation.base)
      (cursor : position.output = continuation.output)
      (resumed : caller.index ≠ 0)
      (rest : ActivationPositions p body blocks first rootResult rootLabel position.result position.ret src saved) :
      ActivationPositions p body blocks first rootResult rootLabel (continuation.base + dst) continuation.label
        ((caller, dst) :: src) (continuation :: saved)

/-- The active and suspended source frames and the observable trial state
    agree with the flattened target at a source instruction boundary. -/
structure ActivationStateMatches (p : Program) (calls : List Invocation) (setup body : VeIR.Output) (blocks : Blocks) (layout : MemoryLayout)
    (slots first capacity invocation rootResult : Nat) (rootLabel : String) (cfg : SourceConfig) (target : VeIRCore.Frame)
    (position : ActivationPosition p body blocks first cfg.frame) (saved : List (CallContinuation blocks first))
    (trace : Array (Nat × MemEvent)) (vars : Array (Option UInt64)) : Prop where
  normalized : sourceBlockLocals cfg.frame position.block = .ok vars
  localCount : vars.size = position.plan.fn.locals
  ready : ExprFrameReady blocks setup layout slots first capacity position.instance_.base vars position.output target
  localStart : first ≤ position.instance_.base
  localEnd : position.instance_.base + position.plan.fn.locals ≤ slots
  stackCursors : ActivationPositions p body blocks first rootResult rootLabel position.result position.ret cfg.stack saved
  stackSlots : CallStackMatches blocks first target.state position.instance_.base cfg.stack saved
  memory : ActivationMemory layout cfg.state.memory target.state
  events : ActivationTrace capacity trace target.state
  sourceEvents : trace.map Prod.snd = cfg.state.trace
  traceTags : IndexedTraceTags calls trace
  invocationCell : backingCell target.state .arena VeIR.invocationSlot = some invocation.toUInt64

/-- A newly entered activation starts at the exact emitted prefix for its
    first source block and before its first source statement. -/
theorem ActivationEntryPlan.position
    {p : Program} {id result : Nat} {ret : String} {ancestors : List Nat} {body : VeIR.Output} {first : Nat}
    {instance_ : VeIR.Instance} {blocks : Blocks} {source : Silmaril.Machine.BNIL.Frame} {opened : VeIR.Output}
    {dest : VeIRCore.Block} (entry : ActivationEntryPlan p id result ret ancestors body first instance_ blocks source opened dest)
    (lookup : source.func.blocks.find? (·.label == source.pc) = some entry.activation.sourceEntry) :
    ∃ position : ActivationPosition p body blocks first source,
      position.id = id ∧ position.result = result ∧ position.ret = ret ∧ position.ancestors = ancestors ∧
      position.instance_ = instance_ ∧ position.output = opened ∧ position.block = entry.activation.sourceEntry := by
  have initial := veir_activationCursor_entry p id instance_.base entry.activation.bodyDepth ancestors
    entry.activation.sourceEntry entry.entry.opened
  have cursor : ActivationCursor p id instance_.base entry.activation.bodyDepth ancestors entry.activation.sourceEntry
      source.index entry.entry.opened opened := by
    rw [entry.index]
    exact initial.trans (congrArg (fun o => Except.ok (PUnit.unit, o)) entry.output)
  exact ⟨⟨id, result, ret, ancestors, instance_, entry.activation, entry.activation.sourceEntry, entry.entry,
    opened, entry.func, lookup, entry.localCount, cursor⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Locate the actual lowering of the current source statement and the
    builder cursor used by the next source instruction. -/
theorem ActivationPosition.statementAt {p : Program} {body : VeIR.Output} {blocks : Blocks} {first : Nat}
    {frame : Silmaril.Machine.BNIL.Frame} (position : ActivationPosition p body blocks first frame)
    (stmt : Stmt) (found : position.block.body[frame.index]? = some stmt) (opened : OpenPoint position.output) :
    ∃ out, (activationStatement p position.id position.instance_.base position.plan.bodyDepth position.ancestors stmt).run
      position.output = .ok (PUnit.unit, out) ∧
      ActivationCursor p position.id position.instance_.base position.plan.bodyDepth position.ancestors position.block
        (frame.index + 1) position.blockPlan.opened out ∧ OutputExtends out body ∧
      ActivationExtends 0 position.output out ∧ OpenPoint out :=
  veir_activationCursor_statement p position.id position.instance_.base position.plan.bodyDepth position.ancestors
    position.block position.blockPlan.opened position.output position.blockPlan.beforeTerm body frame.index stmt
    position.cursor found opened position.blockPlan.statements position.blockPlan.termExt

/-- If the source is at the block's terminator, its cursor is the exact
    builder state from which that terminator was emitted. -/
theorem ActivationPosition.terminatorAt {p : Program} {body : VeIR.Output} {blocks : Blocks} {first : Nat}
    {frame : Silmaril.Machine.BNIL.Frame} (position : ActivationPosition p body blocks first frame)
    (noStatement : position.block.body[frame.index]? = none) :
    (activationTerminator p position.plan.fn position.id position.instance_.base position.result position.plan.bodyDepth
      position.ancestors position.plan.site position.ret position.block.label position.block.term).run
      position.output = .ok (PUnit.unit, position.blockPlan.after) := by
  have current := veir_activationCursor_terminator p position.id position.instance_.base position.plan.bodyDepth
    position.ancestors position.block position.blockPlan.opened position.output position.blockPlan.beforeTerm frame.index
    position.cursor noStatement position.blockPlan.statements
  rw [current]
  exact position.blockPlan.term

/-- A source instruction advances within the same activation. This also
    records the old active frame's position when a direct call suspends it. -/
def ActivationPosition.advance {p : Program} {body : VeIR.Output} {blocks : Blocks} {first : Nat}
    {frame next : Silmaril.Machine.BNIL.Frame} (position : ActivationPosition p body blocks first frame)
    (out : VeIR.Output) (func : next.func = frame.func) (pc : next.pc = frame.pc)
    (index : next.index = frame.index + 1) (size : next.vars.size = frame.vars.size)
    (cursor : ActivationCursor p position.id position.instance_.base position.plan.bodyDepth position.ancestors position.block
      (frame.index + 1) position.blockPlan.opened out) : ActivationPosition p body blocks first next where
  id := position.id
  result := position.result
  ret := position.ret
  ancestors := position.ancestors
  instance_ := position.instance_
  plan := position.plan
  block := position.block
  blockPlan := position.blockPlan
  output := out
  func := func.trans position.func
  lookup := by rw [func, pc]; exact position.lookup
  localCount := size.trans position.localCount
  cursor := by rw [index]; exact cursor

end Silmaril.Proofs.Machine.BNIL.VeIRSound
