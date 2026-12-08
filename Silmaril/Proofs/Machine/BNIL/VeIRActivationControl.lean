module

public import Silmaril.Proofs.Machine.BNIL.VeIRActivationCalls
import all Silmaril.Proofs.Machine.BNIL.VeIRActivationCalls
import all Silmaril.Proofs.Machine.BNIL.VeIRActivationLowering
import all Silmaril.Proofs.Machine.BNIL.VeIRExpr
import all Silmaril.Proofs.Machine.BNIL.VeIRMemory
import all Silmaril.Proofs.Machine.BNIL.VeIRSource

public section

namespace Silmaril.Proofs.Machine.BNIL.VeIRSound

open Silmaril.Machine.BNIL VeIRCore

/-- The source keeps the old locals on a jump until it executes the target
    block's leading phis. The projected edge implements them before entry. -/
@[expose] def sourceJump (cfg : SourceConfig) (vars : Array (Option UInt64)) (dest : Nat) : SourceConfig :=
  {cfg with frame := {cfg.frame with pc := dest, prev := some cfg.frame.pc, index := 0, vars := vars}}

/-- The source branch moves control without modifying the stack or trial state. -/
theorem veir_sourceStep_br (p : Program) (layout : MemoryLayout) (tag : UInt64) (cfg : SourceConfig)
    (block : Silmaril.Machine.BNIL.Block) (vars : Array (Option UInt64)) (target : Nat)
    (found : cfg.frame.func.blocks.find? (·.label == cfg.frame.pc) = some block)
    (phi : sourceBlockLocals cfg.frame block = .ok vars)
    (endOfBody : block.body[cfg.frame.index]? = none) (term : block.term = .br target) :
    sourceStep p layout tag cfg = .ok (.next (sourceJump cfg vars target)) := by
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
    cases Except.ok.inj phi
    simp only [h, endOfBody, term]
    rfl

/-- The source conditional evaluates one condition and records the original
    block as the predecessor of the chosen successor. -/
theorem veir_sourceStep_condBr (p : Program) (layout : MemoryLayout) (tag : UInt64) (cfg : SourceConfig)
    (block : Silmaril.Machine.BNIL.Block) (vars : Array (Option UInt64)) (test : Expr) (yes no : Nat)
    (found : cfg.frame.func.blocks.find? (·.label == cfg.frame.pc) = some block)
    (phi : sourceBlockLocals cfg.frame block = .ok vars)
    (endOfBody : block.body[cfg.frame.index]? = none) (term : block.term = .condBr test yes no) :
    sourceStep p layout tag cfg = (do
      let condition ← eval vars test
      return .next (sourceJump cfg vars (if condition != 0 then yes else no))) := by
  simp only [sourceBlockLocals] at phi
  unfold sourceStep sourceIteration
  dsimp only
  rw [found]
  dsimp only
  split at phi
  · rename_i h
    simp only [h, ite_true, phi, endOfBody, term]
    simp only [bind, Except.bind, pure, Except.pure]
    cases eval vars test <;> rfl
  · rename_i h
    cases Except.ok.inj phi
    simp only [h, endOfBody, term]
    cases eval cfg.frame.vars test <;> rfl

/-- A lowered destination at the start of a source block, together with the
    reconstruction facts needed to enter it from its predecessor. -/
structure BranchEntry (fn : Function) (site : String) (prev target : Nat) (blocks : Blocks) (first count : Nat)
    extends ActivationSuccessor fn site prev target blocks count where
  output : VeIR.Output
  point : ∀ st, AtPoint blocks output ⟨targetBlock, 0, st⟩
  openBlock : OpenPoint output
  pool : ConstantsDeclared output
  firstSlot : output.firstLocalSlot = first
  emptyCache : output.localValues = {}

/-- A branch matches the successor after its pending source phis. -/
theorem veir_sourceJump_locals {cfg : SourceConfig} {vars : Array (Option UInt64)} {fn : Function}
    {site : String} {target : Nat} {blocks : Blocks}
    (destination : ActivationSuccessor fn site cfg.frame.pc target blocks vars.size) :
    sourceBlockLocals (sourceJump cfg vars target).frame destination.source =
      .ok (applyPhiSlots vars destination.pairs vars) := by
  unfold sourceBlockLocals
  simp only [sourceJump, beq_self_eq_true, ite_true, veir_phiValues_eq_slots]
  rw [destination.sources]
  rfl

private theorem BranchEntry.ready {blocks : Blocks} {setup : VeIR.Output} {layout : MemoryLayout}
    {slots first capacity base target : Nat} {site : String} {fn : Function} {cfg : SourceConfig}
    {vars : Array (Option UInt64)} {out : VeIRCore.Frame}
    (destination : BranchEntry fn site cfg.frame.pc target blocks first vars.size)
    (eq : out.block = destination.targetBlock) (zero : out.index = 0)
    (fixed : ActivationFixed setup layout slots first capacity out.state)
    (locals : LocalsMatch out.state base (applyPhiSlots vars destination.pairs vars)) :
    ExprFrameReady blocks setup layout slots first capacity base
      (applyPhiSlots vars destination.pairs vars) destination.output out := by
  have atDest : AtPoint blocks destination.output out := by
    cases out
    cases eq
    cases zero
    exact destination.point _
  exact ExprFrameReady.atEmptyEntry atDest destination.openBlock destination.pool destination.firstSlot
    destination.emptyCache fixed locals

/-- Execute the actual lowered unconditional edge. On arrival the source
    block's leading phis have already been simulated, with an empty cache. -/
theorem veir_unconditionalBranch_steps {blocks : Blocks} {setup body : VeIR.Output} {mod : VeIRModule}
    {layout : MemoryLayout} {slots first capacity base target : Nat} {trap : VeIRCore.Block}
    {vars : Array (Option UInt64)} {s t : VeIR.Output} {start : VeIRCore.Frame}
    (env : ExprEnvironment blocks setup body mod layout slots first capacity trap)
    (ready : ExprFrameReady blocks setup layout slots first capacity base vars s start)
    (slice : first ≤ base) (fits : base + vars.size ≤ slots) (traceBelow : VeIR.traceCountSlot < first)
    (p : Program) (fn : Function) (id result depth : Nat) (ancestors : List Nat) (site ret : String)
    (tag : UInt64) (cfg : SourceConfig) (block : Silmaril.Machine.BNIL.Block) (sameFunction : cfg.frame.func = fn)
    (found : cfg.frame.func.blocks.find? (·.label == cfg.frame.pc) = some block)
    (phi : sourceBlockLocals cfg.frame block = .ok vars)
    (endOfBody : block.body[cfg.frame.index]? = none) (term : block.term = .br target)
    (saved : List (CallContinuation blocks first)) (stack : CallStackMatches blocks first start.state base cfg.stack saved)
    (memory : ActivationMemory layout cfg.state.memory start.state)
    (trace : Array (Nat × MemEvent)) (events : ActivationTrace capacity trace start.state)
    (seen : Std.HashSet String) (checked : checkDefinitions mod.blocks = .ok seen)
    (header : VeIRCore.Block) (headerAt : mod.blocks[0]? = some header) (notHeader : start.block.label ≠ header.label)
    (fixedInHeader : ∀ name, RuntimeName setup layout slots first name → name ∈ header.definitions)
    (destination : BranchEntry fn site cfg.frame.pc target blocks first vars.size)
    (built : (activationTerminator p fn id base result depth ancestors site ret cfg.frame.pc (.br target)).run s =
      .ok (PUnit.unit, t)) (extension : OutputExtends t body) :
    ∃ fuel out, Steps blocks mod.returnCount start fuel out ∧
      match sourceStep p layout tag cfg with
      | .ok (.next next) => ∃ normalized,
          next.frame.func.blocks.find? (·.label == next.frame.pc) = some destination.source ∧
          sourceBlockLocals next.frame destination.source = .ok normalized ∧
          ExprFrameReady blocks setup layout slots first capacity base normalized destination.output out ∧
          CallStackMatches blocks first out.state base next.stack saved ∧
          ActivationMemory layout next.state.memory out.state ∧ ActivationTrace capacity trace out.state ∧
          ∀ (b : Buffer) (i : Nat), i < first → backingCell out.state b i = backingCell start.state b i
      | _ => False := by
  change (VeIR.edge site fn base cfg.frame.pc target).run s = .ok ((), t) at built
  obtain ⟨fuel, st, ran, locals, fixed, foreign, outside⟩ :=
    veir_edge_steps env.assembly s t start site fn base cfg.frame.pc target destination.source layout slots first capacity vars
      ready.point extension built destination.found destination.pairs destination.sources destination.unique destination.bounded
      ready.fixed ready.locals slice fits seen checked header headerAt notHeader fixedInHeader
      destination.targetBlock destination.resolved destination.noArgs
  rw [veir_sourceStep_br p layout tag cfg block vars target found phi endOfBody term]
  refine ⟨fuel, ⟨destination.targetBlock, 0, st⟩, ran, applyPhiSlots vars destination.pairs vars, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [sourceJump, sameFunction] using destination.found
  · exact veir_sourceJump_locals destination.toActivationSuccessor
  · exact destination.ready rfl rfl fixed locals
  · exact stack.ofSlotsBelow (fun b i before => outside b i (.inl before))
  · exact memory.ofUnchangedBuffers foreign
  · exact events.ofUnchangedBuffers (foreign .trace (by decide) (by decide))
      (outside .arena _ (.inl (by omega)))
  · exact fun b i below => outside b i (.inl (by omega))

/-- Execute a lowered conditional, including only the selected edge's phi
    copies. Undefined condition operands reach the same trap block used by
    expression lowering. -/
theorem veir_conditionalBranch_steps {blocks : Blocks} {setup body : VeIR.Output} {mod : VeIRModule}
    {layout : MemoryLayout} {slots first capacity base yes no : Nat} {trap : VeIRCore.Block}
    {vars : Array (Option UInt64)} {s t : VeIR.Output} {start : VeIRCore.Frame}
    (env : ExprEnvironment blocks setup body mod layout slots first capacity trap)
    (ready : ExprFrameReady blocks setup layout slots first capacity base vars s start)
    (slice : first ≤ base) (fits : base + vars.size ≤ slots) (traceBelow : VeIR.traceCountSlot < first)
    (p : Program) (fn : Function) (id result depth : Nat) (ancestors : List Nat) (site ret : String)
    (tag : UInt64) (cfg : SourceConfig) (block : Silmaril.Machine.BNIL.Block) (sameFunction : cfg.frame.func = fn)
    (found : cfg.frame.func.blocks.find? (·.label == cfg.frame.pc) = some block)
    (phi : sourceBlockLocals cfg.frame block = .ok vars)
    (test : Expr) (valid : test.validate vars.size = .ok ()) (boolean : test.width = 1)
    (endOfBody : block.body[cfg.frame.index]? = none) (term : block.term = .condBr test yes no)
    (saved : List (CallContinuation blocks first)) (stack : CallStackMatches blocks first start.state base cfg.stack saved)
    (memory : ActivationMemory layout cfg.state.memory start.state)
    (trace : Array (Nat × MemEvent)) (events : ActivationTrace capacity trace start.state)
    (seen : Std.HashSet String) (checked : checkDefinitions mod.blocks = .ok seen)
    (header : VeIRCore.Block) (headerAt : mod.blocks[0]? = some header)
    (armLabels : ∀ n : Nat, s!"onTrue{n}" ≠ header.label ∧ s!"onFalse{n}" ≠ header.label)
    (fixedInHeader : ∀ name, RuntimeName setup layout slots first name → name ∈ header.definitions)
    (ifTrue : BranchEntry fn site cfg.frame.pc yes blocks first vars.size)
    (ifFalse : BranchEntry fn site cfg.frame.pc no blocks first vars.size)
    (built : (activationTerminator p fn id base result depth ancestors site ret cfg.frame.pc (.condBr test yes no)).run s =
      .ok (PUnit.unit, t)) (extension : OutputExtends t body) :
    ∃ fuel out, Steps blocks mod.returnCount start fuel out ∧
      match sourceStep p layout tag cfg with
      | .error _ => ActivationTrap blocks setup layout slots first capacity out
      | .ok (.returned _ _) => False
      | .ok (.next next) => ∃ (destination : BranchEntry fn site cfg.frame.pc next.frame.pc blocks first vars.size) (normalized : Array (Option UInt64)),
          next.frame.func.blocks.find? (·.label == next.frame.pc) = some destination.source ∧
          sourceBlockLocals next.frame destination.source = .ok normalized ∧
          ExprFrameReady blocks setup layout slots first capacity base normalized destination.output out ∧
          CallStackMatches blocks first out.state base next.stack saved ∧
          ActivationMemory layout next.state.memory out.state ∧ ActivationTrace capacity trace out.state ∧
          ∀ (b : Buffer) (i : Nat), i < first → backingCell out.state b i = backingCell start.state b i := by
  obtain ⟨fuel, out, ran, observed⟩ := veir_activationCond_steps env ready slice fits test valid boolean p fn id result depth
    ancestors site ret built extension seen checked header headerAt armLabels fixedInHeader ifTrue.toActivationSuccessor
    ifFalse.toActivationSuccessor
  rw [veir_sourceStep_condBr p layout tag cfg block vars test yes no found phi endOfBody term]
  cases condition : eval vars test with
  | error _ =>
    rw [condition] at observed
    exact ⟨fuel, out, ran, observed⟩
  | ok bit =>
    rw [condition] at observed
    have landed {label : Nat} (dest : BranchEntry fn site cfg.frame.pc label blocks first vars.size)
        (map : out.block = dest.targetBlock) (index : out.index = 0)
        (locals : LocalsMatch out.state base (applyPhiSlots vars dest.pairs vars))
        (fixed : ActivationFixed setup layout slots first capacity out.state)
        (foreign : ∀ b : Buffer, b ≠ .arena → b ≠ .localInit → out.state.memory[b]? = start.state.memory[b]?)
        (outside : ∀ (b : Buffer) (i : Nat), i < base ∨ base + vars.size ≤ i →
          backingCell out.state b i = backingCell start.state b i) :
        ∃ (dest : BranchEntry fn site cfg.frame.pc label blocks first vars.size) (normalized : Array (Option UInt64)),
          (sourceJump cfg vars label).frame.func.blocks.find? (·.label == (sourceJump cfg vars label).frame.pc) =
            some dest.source ∧
          sourceBlockLocals (sourceJump cfg vars label).frame dest.source = .ok normalized ∧
          ExprFrameReady blocks setup layout slots first capacity base normalized dest.output out ∧
          CallStackMatches blocks first out.state base cfg.stack saved ∧
          ActivationMemory layout cfg.state.memory out.state ∧ ActivationTrace capacity trace out.state ∧
          ∀ (b : Buffer) (i : Nat), i < first → backingCell out.state b i = backingCell start.state b i := by
      exact ⟨dest, _, by simpa only [sourceJump, sameFunction] using dest.found,
        veir_sourceJump_locals dest.toActivationSuccessor, dest.ready map index fixed locals,
        stack.ofSlotsBelow (fun b i before => outside b i (.inl before)), memory.ofUnchangedBuffers foreign,
        events.ofUnchangedBuffers (foreign .trace (by decide) (by decide)) (outside .arena _ (.inl (by omega))), fun b i below => outside b i (.inl (by omega))⟩
    refine ⟨fuel, out, ran, ?_⟩
    by_cases zero : bit = 0
    · subst bit
      exact landed ifFalse observed.1 observed.2.1 observed.2.2.1 observed.2.2.2.1 observed.2.2.2.2.1 observed.2.2.2.2.2
    · have conditionTrue : (bit != 0) = true := by simpa using zero
      simp only [conditionTrue, ite_true, bind, Except.bind, pure, Except.pure]
      simp only [ite_eq_left zero] at observed
      exact landed ifTrue observed.1 observed.2.1 observed.2.2.1 observed.2.2.2.1 observed.2.2.2.2.1 observed.2.2.2.2.2

/-- An assignment changes only one active local. Suspended callers, byte
    memory and accumulated events survive the exact source transition. -/
theorem veir_assignmentStack_steps {blocks : Blocks} {setup body : VeIR.Output} {mod : VeIRModule}
    {layout : MemoryLayout} {slots first capacity base dst : Nat} {trap : VeIRCore.Block}
    {vars : Array (Option UInt64)} {s t : VeIR.Output} {start : VeIRCore.Frame}
    (env : ExprEnvironment blocks setup body mod layout slots first capacity trap)
    (ready : ExprFrameReady blocks setup layout slots first capacity base vars s start)
    (slice : first ≤ base) (fits : base + vars.size ≤ slots) (bound : dst < vars.size)
    (traceBelow : VeIR.traceCountSlot < first)
    (e : Expr) (valid : e.validate vars.size = .ok ())
    (p : Program) (id depth : Nat) (ancestors : List Nat) (tag : UInt64) (cfg : SourceConfig)
    (block : Silmaril.Machine.BNIL.Block)
    (found : cfg.frame.func.blocks.find? (·.label == cfg.frame.pc) = some block)
    (phi : sourceBlockLocals cfg.frame block = .ok vars)
    (statement : block.body[cfg.frame.index]? = some (.assign dst e))
    (saved : List (CallContinuation blocks first)) (stack : CallStackMatches blocks first start.state base cfg.stack saved)
    (memory : ActivationMemory layout cfg.state.memory start.state)
    (trace : Array (Nat × MemEvent)) (events : ActivationTrace capacity trace start.state)
    (built : (activationStatement p id base depth ancestors (.assign dst e)).run s = .ok (PUnit.unit, t))
    (extension : OutputExtends t body) :
    ∃ fuel out, Steps blocks mod.returnCount start fuel out ∧
      match sourceStep p layout tag cfg with
      | .error _ => ActivationTrap blocks setup layout slots first capacity out
      | .ok (.returned _ _) => False
      | .ok (.next next) => ExprFrameReady blocks setup layout slots first capacity base next.frame.vars t out ∧
          CallStackMatches blocks first out.state base next.stack saved ∧
          ActivationMemory layout next.state.memory out.state ∧ ActivationTrace capacity trace out.state ∧
          ∀ (b : Buffer) (i : Nat), i < first → backingCell out.state b i = backingCell start.state b i := by
  obtain ⟨fuel, out, executed, observed⟩ := veir_assignment_steps env ready slice fits bound e valid p id depth ancestors
    tag cfg block found phi statement built extension
  have source := veir_sourceStep_assign p layout tag cfg block vars dst e found phi statement
  rw [source] at observed ⊢
  refine ⟨fuel, out, executed, ?_⟩
  cases evaluation : eval vars e with
  | error _ => rw [evaluation] at observed; exact observed
  | ok word =>
    rw [evaluation] at observed
    obtain ⟨readyAfter, foreign, other⟩ := observed
    exact ⟨readyAfter, stack.ofSlotsBelow (fun b i before => other b i (by omega)),
      memory.ofUnchangedBuffers foreign, events.ofUnchangedBuffers (foreign .trace (by decide) (by decide))
        (other .arena _ (by omega)), fun b i below => other b i (by omega)⟩

end Silmaril.Proofs.Machine.BNIL.VeIRSound
