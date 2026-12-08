module

public import Silmaril.Proofs.Machine.BNIL.VeIRActivationTransitions
import all Silmaril.Proofs.Machine.BNIL.VeIRActivationPositions
import all Silmaril.Proofs.Machine.BNIL.VeIRActivationControl
import all Silmaril.Proofs.Machine.BNIL.VeIRCFG

public section

namespace Silmaril.Proofs.Machine.BNIL.VeIRSound

open Silmaril.Machine.BNIL VeIRCore

/-- The module namespace facts needed to separate phi captures from the
    fixed definitions in the entry block. -/
structure PhiEnvironment (setup : VeIR.Output) (layout : MemoryLayout) (slots first : Nat)
    (mod : VeIRModule) where
  seen : Std.HashSet String
  checked : checkDefinitions mod.blocks = .ok seen
  header : VeIRCore.Block
  headerAt : mod.blocks[0]? = some header
  headerLabel : header.label = "entry"
  fixed : ∀ name, RuntimeName setup layout slots first name → name ∈ header.definitions

private theorem bodyPoint_notHeader {setup body out : VeIR.Output} {mod : VeIRModule} {blocks : Blocks}
    (assembly : BodyAssembly setup body mod blocks) (extension : OutputExtends out body)
    (frame : VeIRCore.Frame) (point : AtPoint blocks out frame) (header : VeIRCore.Block)
    (head : mod.blocks[0]? = some header) : frame.block.label ≠ header.label := by
  obtain ⟨blk, atPoint, mapped, _⟩ := point
  obtain ⟨final, lookup, ext⟩ := extension.blocks out.point blk atPoint
  let i := setup.blocks.size + out.point
  have finalAt : (setup.blocks ++ body.blocks)[i]? = some final := by
    rw [Array.getElem?_append_right (by simp [i])]
    simpa [i] using lookup
  obtain ⟨term, closed⟩ : ∃ term, final.term = some term := by
    have emitted := assembly.assembly
    unfold VeIR.finishModule at emitted
    obtain ⟨_, compiled, _⟩ := veir_except_bind_ok emitted
    obtain ⟨_, checked, _⟩ := mapIdxM_at _ _ _ compiled i final finalAt
    cases h : final.term with
    | none => simp [h] at checked
    | some term => exact ⟨term, rfl⟩
  have last := veir_finishModule_block setup body mod mod.returnCount i final term assembly.assembly finalAt closed
  let target : VeIRCore.Block :=
    ⟨final.label, final.args, if i == 0 then setup.constantDecls ++ final.body else final.body, term⟩
  have inMap := (veir_buildBlockMap_sound _ _ assembly.blockMap).2.1 target
    (Array.mem_toList_iff.mpr (Array.mem_iff_getElem.mpr
      ⟨i, (Array.getElem?_eq_some_iff.mp last).1, (Array.getElem?_eq_some_iff.mp last).2⟩))
  have same : frame.block = target := by
    apply Option.some.inj
    exact mapped.symm.trans (ext.label ▸ inMap)
  have headLabel : (mod.blocks.toList.map (·.label))[0]? = some header.label := by
    simp only [List.getElem?_map, Array.getElem?_toList, head, Option.map_some]
  have targetLabel : (mod.blocks.toList.map (·.label))[i]? = some frame.block.label := by
    simp only [List.getElem?_map, Array.getElem?_toList, last, Option.map_some, same, target]
  intro equal
  have unique := (veir_buildBlockMap_sound _ _ assembly.blockMap).1
  have bound := (List.getElem?_eq_some_iff.mp targetLabel).1
  have equalSlots : (mod.blocks.toList.map (·.label))[i]? = (mod.blocks.toList.map (·.label))[0]? := by
    rw [targetLabel, equal, headLabel]
  have impossible : i = 0 := unique.eq_of_getElem?_eq bound equalSlots
  have positive := assembly.header
  change setup.blocks.size + out.point = 0 at impossible
  omega

private theorem ActivationPosition.blockMember {p : Program} {body : VeIR.Output} {blocks : Blocks} {first : Nat}
    {cfg : SourceConfig} (position : ActivationPosition p body blocks first cfg.frame) :
    position.block ∈ position.plan.fn.blocks := by
  have found : position.plan.fn.blocks.find? (·.label == cfg.frame.pc) = some position.block :=
    position.func ▸ position.lookup
  obtain ⟨_, i, bound, atIndex, _⟩ := Array.find?_eq_some_iff_getElem.mp found
  exact Array.mem_iff_getElem.mpr ⟨i, bound, atIndex⟩

private theorem ActivationPosition.labelAt {p : Program} {body : VeIR.Output} {blocks : Blocks} {first : Nat}
    {cfg : SourceConfig} (position : ActivationPosition p body blocks first cfg.frame) : position.block.label = cfg.frame.pc :=
  beq_iff_eq.mp (Array.find?_eq_some_iff_getElem.mp position.lookup).1

private theorem branchRelated {calls : List Invocation} {p : Program} {setup body : VeIR.Output} {blocks : Blocks} {layout : MemoryLayout}
    {slots first capacity invocation rootResult : Nat} {rootLabel : String} {cfg : SourceConfig}
    {start out : VeIRCore.Frame} {position : ActivationPosition p body blocks first cfg.frame}
    {saved : List (CallContinuation blocks first)} {trace : Array (Nat × MemEvent)} {vars : Array (Option UInt64)}
    (before : ActivationStateMatches p calls setup body blocks layout slots first capacity invocation rootResult rootLabel
      cfg start position saved trace vars) (pc : Nat)
    (branch : BranchEntry position.plan.fn position.plan.site cfg.frame.pc pc blocks first vars.size)
    (block : ActivationBlockPlan position.plan blocks branch.source) (output : branch.output = block.opened)
    (ready : ExprFrameReady blocks setup layout slots first capacity position.instance_.base (applyPhiSlots vars branch.pairs vars) branch.output out)
    (callers : CallStackMatches blocks first out.state position.instance_.base cfg.stack saved)
    (memory : ActivationMemory layout cfg.state.memory out.state) (events : ActivationTrace capacity trace out.state)
    (invocationCell : backingCell out.state .arena VeIR.invocationSlot = some invocation.toUInt64) :
    ActivationRelated p calls setup body blocks layout slots first capacity invocation rootResult rootLabel (sourceJump cfg vars pc) out := by
  let next : ActivationPosition p body blocks first (sourceJump cfg vars pc).frame :=
    position.jump vars before.localCount branch block
  have normalized : sourceBlockLocals (sourceJump cfg vars pc).frame branch.source =
      .ok (applyPhiSlots vars branch.pairs vars) := veir_sourceJump_locals branch.toActivationSuccessor
  have count := (applyPhiSlots_size vars branch.pairs vars).trans before.localCount
  rw [output] at ready
  exact ⟨next, saved, trace, _, ⟨normalized, count, ready, before.localStart, before.localEnd,
    before.stackCursors, callers, memory, events, before.sourceEvents, before.traceTags, invocationCell⟩⟩

private theorem destinationAt {p : Program} {setup body : VeIR.Output} {mod : VeIRModule} {blocks : Blocks}
    {first : Nat} {cfg : SourceConfig} (position : ActivationPosition p body blocks first cfg.frame)
    (assembly : BodyAssembly setup body mod blocks) (verified : p.validate = .ok ()) (pc count : Nat)
    (size : count = position.plan.fn.locals) (edge : pc ∈ position.block.term.successors) :
    ∃ (branch : BranchEntry position.plan.fn position.plan.site cfg.frame.pc pc blocks first count)
      (compiled : ActivationBlockPlan position.plan blocks branch.source), branch.output = compiled.opened := by
  rw [size, ← position.labelAt]
  obtain ⟨branch, compiled, output, _⟩ := veir_validated_branch_entry assembly position.plan verified position.block
    position.blockMember pc edge
  exact ⟨branch, compiled, output⟩

/-- The unconditional source branch executes the emitted phi edge and
    re-establishes the source relation at the compiled successor cursor. -/
theorem veir_branchTransition_steps {calls : List Invocation} {p : Program} {setup body : VeIR.Output} {blocks : Blocks}
    {layout : MemoryLayout} {mod : VeIRModule} {trap : VeIRCore.Block}
    {slots first capacity invocation rootResult : Nat} {rootLabel : String} {tag : UInt64}
    {cfg : SourceConfig} {start : VeIRCore.Frame} {position : ActivationPosition p body blocks first cfg.frame}
    {saved : List (CallContinuation blocks first)} {trace : Array (Nat × MemEvent)} {vars : Array (Option UInt64)}
    (env : ExprEnvironment blocks setup body mod layout slots first capacity trap)
    (phiEnv : PhiEnvironment setup layout slots first mod)
    (before : ActivationStateMatches p calls setup body blocks layout slots first capacity invocation rootResult rootLabel
      cfg start position saved trace vars) (verified : p.validate = .ok ())
    (traceBelow : VeIR.traceCountSlot < first) (invocationBelow : VeIR.invocationSlot < first)
    (pc : Nat) (endOfBody : position.block.body[cfg.frame.index]? = none) (term : position.block.term = .br pc) :
    ∃ fuel out, Steps blocks mod.returnCount start fuel out ∧
      match sourceStep p layout tag cfg with
      | .ok (.next next) => ActivationRelated p calls setup body blocks layout slots first capacity invocation rootResult rootLabel next out ∧
          ReturnSlotsFramed first rootResult start.state out.state
      | _ => False := by
  have code := position.terminatorAt endOfBody
  rw [term, position.labelAt] at code
  have current := veir_activationCursor_terminator p position.id position.instance_.base position.plan.bodyDepth
    position.ancestors position.block position.blockPlan.opened position.output position.blockPlan.beforeTerm
    cfg.frame.index position.cursor endOfBody position.blockPlan.statements
  have notHeader := bodyPoint_notHeader env.assembly (current.symm ▸ position.blockPlan.termExt)
    start before.ready.point phiEnv.header phiEnv.headerAt
  obtain ⟨destination, compiled, output⟩ := destinationAt position env.assembly verified pc vars.size before.localCount
    (by simp [term, Term.successors])
  have fits : position.instance_.base + vars.size ≤ slots := before.localCount ▸ before.localEnd
  obtain ⟨fuel, out, executed, observed⟩ := veir_unconditionalBranch_steps env before.ready before.localStart fits
    traceBelow p position.plan.fn position.id position.result position.plan.bodyDepth position.ancestors position.plan.site
    position.ret tag cfg position.block position.func position.lookup before.normalized endOfBody term saved before.stackSlots
    before.memory trace before.events phiEnv.seen phiEnv.checked phiEnv.header phiEnv.headerAt notHeader phiEnv.fixed
    destination code position.blockPlan.afterExt
  rw [veir_sourceStep_br p layout tag cfg position.block vars pc position.lookup before.normalized endOfBody term] at observed ⊢
  obtain ⟨norm, _, normalized, ready, callers, memory, events, still⟩ := observed
  have phi := veir_sourceJump_locals (cfg := cfg) destination.toActivationSuccessor
  have same : norm = applyPhiSlots vars destination.pairs vars := Except.ok.inj (normalized.symm.trans phi)
  exact ⟨fuel, out, executed, branchRelated before pc destination compiled output (same ▸ ready) callers memory events
    ((still .arena _ invocationBelow).trans before.invocationCell), fun i _ hi _ => still .arena i hi⟩

/-- The conditional source branch executes only the selected edge and
    reconstructs the same relation, or traps on an undefined condition. -/
theorem veir_condBranchTransition_steps {calls : List Invocation} {p : Program} {setup body : VeIR.Output} {blocks : Blocks}
    {layout : MemoryLayout} {mod : VeIRModule} {trap : VeIRCore.Block}
    {slots first capacity invocation rootResult : Nat} {rootLabel : String} {tag : UInt64}
    {cfg : SourceConfig} {start : VeIRCore.Frame} {position : ActivationPosition p body blocks first cfg.frame}
    {saved : List (CallContinuation blocks first)} {trace : Array (Nat × MemEvent)} {vars : Array (Option UInt64)}
    (env : ExprEnvironment blocks setup body mod layout slots first capacity trap)
    (phiEnv : PhiEnvironment setup layout slots first mod)
    (before : ActivationStateMatches p calls setup body blocks layout slots first capacity invocation rootResult rootLabel
      cfg start position saved trace vars) (verified : p.validate = .ok ())
    (traceBelow : VeIR.traceCountSlot < first) (invocationBelow : VeIR.invocationSlot < first)
    (test : Expr) (yes no : Nat) (valid : test.validate vars.size = .ok ()) (boolean : test.width = 1)
    (endOfBody : position.block.body[cfg.frame.index]? = none) (term : position.block.term = .condBr test yes no) :
    ∃ fuel out, Steps blocks mod.returnCount start fuel out ∧
      match sourceStep p layout tag cfg with
      | .error _ => ActivationTrap blocks setup layout slots first capacity out
      | .ok (.returned _ _) => False
      | .ok (.next next) => ActivationRelated p calls setup body blocks layout slots first capacity invocation rootResult rootLabel next out ∧
          ReturnSlotsFramed first rootResult start.state out.state := by
  have code := position.terminatorAt endOfBody
  rw [term, position.labelAt] at code
  obtain ⟨ifTrue, trueBlock, trueOutput⟩ := destinationAt position env.assembly verified yes vars.size before.localCount
    (by simp [term, Term.successors])
  obtain ⟨ifFalse, falseBlock, falseOutput⟩ := destinationAt position env.assembly verified no vars.size before.localCount
    (by simp [term, Term.successors])
  have fits : position.instance_.base + vars.size ≤ slots := before.localCount ▸ before.localEnd
  have armLabels (n : Nat) : s!"onTrue{n}" ≠ phiEnv.header.label ∧ s!"onFalse{n}" ≠ phiEnv.header.label := by
    rw [phiEnv.headerLabel]
    refine ⟨?_, ?_⟩ <;> intro eq <;> have h := congrArg (fun str : String => str.toList.head?) eq
    · change ("onTrue" ++ toString n).toList.head? = ("entry" : String).toList.head? at h
      rw [String.toList_append] at h
      cases h
    · change ("onFalse" ++ toString n).toList.head? = ("entry" : String).toList.head? at h
      rw [String.toList_append] at h
      cases h
  obtain ⟨fuel, out, executed, observed⟩ := veir_activationCond_steps env before.ready before.localStart fits test valid
    boolean p position.plan.fn position.id position.result position.plan.bodyDepth position.ancestors position.plan.site
    position.ret code position.blockPlan.afterExt phiEnv.seen phiEnv.checked phiEnv.header phiEnv.headerAt armLabels
    phiEnv.fixed ifTrue.toActivationSuccessor ifFalse.toActivationSuccessor
  rw [veir_sourceStep_condBr p layout tag cfg position.block vars test yes no position.lookup before.normalized endOfBody term]
  refine ⟨fuel, out, executed, ?_⟩
  cases tested : eval vars test with
  | error _ => rw [tested] at observed; exact observed
  | ok bit =>
    rw [tested] at observed
    have complete {pc : Nat} (dest : BranchEntry position.plan.fn position.plan.site cfg.frame.pc pc blocks first vars.size)
        (compiled : ActivationBlockPlan position.plan blocks dest.source) (output : dest.output = compiled.opened)
        (landed : out.block = dest.targetBlock) (index : out.index = 0)
        (locals : LocalsMatch out.state position.instance_.base (applyPhiSlots vars dest.pairs vars))
        (fixed : ActivationFixed setup layout slots first capacity out.state)
        (foreign : ∀ b : Buffer, b ≠ .arena → b ≠ .localInit → out.state.memory[b]? = start.state.memory[b]?)
        (outside : ∀ b i, i < position.instance_.base ∨ position.instance_.base + vars.size ≤ i →
          backingCell out.state b i = backingCell start.state b i) :
        ActivationRelated p calls setup body blocks layout slots first capacity invocation rootResult rootLabel (sourceJump cfg vars pc) out ∧
          ReturnSlotsFramed first rootResult start.state out.state :=
      ⟨branchRelated before pc dest compiled output (dest.ready landed index fixed locals)
        (before.stackSlots.ofSlotsBelow (fun b i h => outside b i (.inl h)))
        (before.memory.ofUnchangedBuffers foreign)
        (before.events.ofUnchangedBuffers (foreign .trace (by decide) (by decide)) (outside .arena _ (.inl (Nat.lt_of_lt_of_le traceBelow before.localStart))))
        ((outside .arena _ (.inl (Nat.lt_of_lt_of_le invocationBelow before.localStart))).trans before.invocationCell),
        fun i _ hi _ => outside .arena i (.inl (Nat.lt_of_lt_of_le hi before.localStart))⟩
    by_cases zero : bit = 0
    · have taken : (bit != 0) = false := by simp [zero]
      simp only [ite_eq_right (fun h : bit ≠ 0 => h zero)] at observed
      simp only [bind, Except.bind, pure, Except.pure, taken, Bool.false_eq_true, ite_false]
      obtain ⟨landed, index, locals, fixed, foreign, outside⟩ := observed
      exact complete ifFalse falseBlock falseOutput landed index locals fixed foreign outside
    · have taken : (bit != 0) = true := by simpa using zero
      simp only [ite_eq_left zero] at observed
      simp only [bind, Except.bind, pure, Except.pure, taken, ite_true]
      obtain ⟨landed, index, locals, fixed, foreign, outside⟩ := observed
      exact complete ifTrue trueBlock trueOutput landed index locals fixed foreign outside

end Silmaril.Proofs.Machine.BNIL.VeIRSound
