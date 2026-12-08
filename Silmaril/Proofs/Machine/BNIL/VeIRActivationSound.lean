module

public import Silmaril.Proofs.Machine.BNIL.VeIRActivationBranchStep
public import Silmaril.Proofs.Machine.BNIL.VeIRActivationMemoryStep
import all Silmaril.Proofs.Machine.BNIL.VeIRActivationBranchStep

public section

namespace Silmaril.Proofs.Machine.BNIL.VeIRSound

open Silmaril.Machine.BNIL VeIRCore

/-- Every non-memory transition preserves a bounded trace in its successor
    relation. A memory instruction may instead stop at capacity. -/
@[expose] def ActivationStepOutcome (p : Program) (calls : List Invocation) (setup body : VeIR.Output) (blocks : Blocks)
    (layout : MemoryLayout) (slots first capacity invocation rootResult : Nat) (rootLabel : String)
    (start out : VeIRCore.Frame) (stepResult : Except String SourceStep) : Prop :=
  match stepResult with
  | .error _ => ActivationTrap blocks setup layout slots first capacity out
  | .ok (.returned word state) => ActivationReturned calls setup blocks layout slots first capacity rootResult rootLabel word state out ∧
      ReturnSlotsFramed first rootResult start.state out.state
  | .ok (.next next) => if next.state.trace.size ≤ capacity then
      ActivationRelated p calls setup body blocks layout slots first capacity invocation rootResult rootLabel next out ∧
        ReturnSlotsFramed first rootResult start.state out.state
    else ActivationTrap blocks setup layout slots first capacity out

private theorem nonMemoryStepOutcome {calls : List Invocation} {p : Program} {setup body : VeIR.Output} {blocks : Blocks} {layout : MemoryLayout}
    {slots first capacity invocation rootResult : Nat} {rootLabel : String} {start out : VeIRCore.Frame}
    {effect : Except String SourceStep}
    (observed : match effect with
      | .error _ => ActivationTrap blocks setup layout slots first capacity out
      | .ok (.returned word state) => ActivationReturned calls setup blocks layout slots first capacity rootResult rootLabel word state out ∧
        ReturnSlotsFramed first rootResult start.state out.state
      | .ok (.next next) => ActivationRelated p calls setup body blocks layout slots first capacity invocation rootResult rootLabel next out ∧
        ReturnSlotsFramed first rootResult start.state out.state) :
    ActivationStepOutcome p calls setup body blocks layout slots first capacity invocation rootResult rootLabel start out effect := by
  cases effect with
  | error _ => exact observed
  | ok step =>
    cases step with
    | returned _ _ => exact observed
    | next next =>
      obtain ⟨⟨position, saved, trace, vars, related⟩, framed⟩ := observed
      have bounded : next.state.trace.size ≤ capacity := by
        rw [← related.sourceEvents, Array.size_map]
        exact related.events.1
      simp only [ActivationStepOutcome, ite_eq_left bounded]
      exact ⟨⟨position, saved, trace, vars, related⟩, framed⟩

private theorem memoryStepOutcome {calls : List Invocation} {p : Program} {setup body : VeIR.Output} {blocks : Blocks} {layout : MemoryLayout}
    {slots first capacity invocation rootResult : Nat} {rootLabel : String} {start out : VeIRCore.Frame}
    {saved : List (CallContinuation blocks first)} {effect : Except String SourceStep}
    (observed : MemoryStepOutcome p calls setup body blocks layout slots first capacity rootResult invocation rootLabel saved start out effect.toOption) :
    ActivationStepOutcome p calls setup body blocks layout slots first capacity invocation rootResult rootLabel start out effect := by
  cases effect with
  | error _ => exact observed
  | ok step =>
    cases step with
    | returned _ _ => exact False.elim observed
    | next next =>
      by_cases bounded : next.state.trace.size ≤ capacity
      · simp only [MemoryStepOutcome, Except.toOption, ite_eq_left bounded] at observed
        obtain ⟨position, trace, vars, related, framed⟩ := observed
        simp only [ActivationStepOutcome, ite_eq_left bounded]
        exact ⟨⟨position, saved, trace, vars, related⟩, framed⟩
      · simpa only [ActivationStepOutcome, MemoryStepOutcome, Except.toOption, ite_eq_right bounded] using observed

/-- Execute one complete source transition at its actual emitted cursor.
    Only the shared load/store runtime is a simulation premise. -/
theorem veir_activationTransition_steps {calls : List Invocation} {p : Program} {setup body : VeIR.Output} {blocks : Blocks}
    {layout : MemoryLayout} {mod : VeIRModule} {trap : VeIRCore.Block}
    {slots first capacity invocation rootResult : Nat} {rootLabel : String} {tag : UInt64}
    (env : ExprEnvironment blocks setup body mod layout slots first capacity trap)
    (phiEnv : PhiEnvironment setup layout slots first mod)
    (accessRuntime : AccessRuntimeAvailable blocks setup layout mod.returnCount slots first capacity body.resumes)
    (verified : p.validate = .ok ()) (slotsFit : body.nextSlot ≤ slots) (reserved : VeIR.memoryResultSlot < first)
    (rootReserved : rootResult < first) (rootNotTrace : rootResult ≠ VeIR.traceCountSlot)
    (dest : VeIRCore.Block) (mapped : blocks[rootLabel]? = some dest) (noArgs : dest.args = [])
    (cfg : SourceConfig) (start : VeIRCore.Frame)
    (tagAt : InvocationTag calls invocation tag)
    (related : ActivationRelated p calls setup body blocks layout slots first capacity invocation rootResult rootLabel cfg start) :
    ∃ fuel out, Steps blocks mod.returnCount start fuel out ∧
      ActivationStepOutcome p calls setup body blocks layout slots first capacity invocation rootResult rootLabel start out
        (sourceStep p layout tag cfg) := by
  obtain ⟨position, saved, trace, vars, before⟩ := related
  have fnMember : position.plan.fn ∈ p.functions := Array.mem_iff_getElem.mpr
    ⟨position.id, (Array.getElem?_eq_some_iff.mp position.plan.sourceFunction).1,
      (Array.getElem?_eq_some_iff.mp position.plan.sourceFunction).2⟩
  have validations := (veir_program_validated p verified position.plan.fn fnMember).2 position.block position.blockMember
  have traceBelow : VeIR.traceCountSlot < first := Nat.lt_trans (by decide) reserved
  have invocationBelow : VeIR.invocationSlot < first := Nat.lt_trans (by decide) reserved
  cases instruction : position.block.body[cfg.frame.index]? with
  | some stmt =>
    have checked := validations.statements stmt (List.mem_iff_getElem.mpr
      ⟨cfg.frame.index, (List.getElem?_eq_some_iff.mp instruction).1, (List.getElem?_eq_some_iff.mp instruction).2⟩)
    rw [← before.localCount] at checked
    cases stmt with
    | assign dst expr =>
      obtain ⟨bound, valid⟩ := checked
      obtain ⟨fuel, out, ran, observed⟩ := veir_assignmentTransition_steps (tag := tag) env before dst expr instruction
        bound valid traceBelow invocationBelow
      exact ⟨fuel, out, ran, nonMemoryStepOutcome (effect := sourceStep p layout tag cfg) (by
        cases actual : sourceStep p layout tag cfg <;> rw [actual] at observed
        case error _ => first | exact observed | exact False.elim observed
        case ok result => cases result <;> first | exact observed | exact False.elim observed)⟩
    | load dst width endian addr =>
      obtain ⟨fuel, out, ran, observed⟩ := veir_activationLoad_at env accessRuntime before tag tagAt verified reserved dst width endian addr instruction
      exact ⟨fuel, out, ran, memoryStepOutcome observed⟩
    | store width endian addr value =>
      obtain ⟨fuel, out, ran, observed⟩ := veir_activationStore_at env accessRuntime before tag tagAt verified reserved width endian addr value instruction
      exact ⟨fuel, out, ran, memoryStepOutcome observed⟩
    | call dst target args =>
      obtain ⟨bound, _, _, _, valid⟩ := checked
      obtain ⟨fuel, out, ran, observed⟩ := veir_directCallTransition_steps (tag := tag) env before dst target args instruction
        bound valid verified slotsFit traceBelow invocationBelow
      exact ⟨fuel, out, ran, nonMemoryStepOutcome (effect := sourceStep p layout tag cfg) (by
        cases actual : sourceStep p layout tag cfg <;> rw [actual] at observed
        case error _ => first | exact observed | exact False.elim observed
        case ok result => cases result <;> first | exact observed | exact False.elim observed)⟩
  | none =>
    have checked := validations.terminator
    rw [← before.localCount] at checked
    cases term : position.block.term with
    | br pc =>
      obtain ⟨fuel, out, ran, observed⟩ := veir_branchTransition_steps (tag := tag) env phiEnv before verified
        traceBelow invocationBelow pc instruction term
      exact ⟨fuel, out, ran, nonMemoryStepOutcome (effect := sourceStep p layout tag cfg) (by
        cases actual : sourceStep p layout tag cfg <;> rw [actual] at observed
        case error _ => first | exact observed | exact False.elim observed
        case ok result => cases result <;> first | exact observed | exact False.elim observed)⟩
    | condBr test yes no =>
      rw [term] at checked
      obtain ⟨valid, boolean⟩ := checked
      obtain ⟨fuel, out, ran, observed⟩ := veir_condBranchTransition_steps (tag := tag) env phiEnv before verified
        traceBelow invocationBelow test yes no valid boolean instruction term
      exact ⟨fuel, out, ran, nonMemoryStepOutcome (effect := sourceStep p layout tag cfg) (by
        cases actual : sourceStep p layout tag cfg <;> rw [actual] at observed
        case error _ => first | exact observed | exact False.elim observed
        case ok result => cases result <;> first | exact observed | exact False.elim observed)⟩
    | tailCall callee args =>
      rw [term] at checked
      obtain ⟨_, _, _, valid⟩ := checked
      obtain ⟨fuel, out, ran, observed⟩ := veir_tailCallTransition_steps (tag := tag) env before callee args instruction
        term valid verified slotsFit traceBelow invocationBelow
      exact ⟨fuel, out, ran, nonMemoryStepOutcome (effect := sourceStep p layout tag cfg) (by
        cases actual : sourceStep p layout tag cfg <;> rw [actual] at observed
        case error _ => first | exact observed | exact False.elim observed
        case ok result => cases result <;> first | exact observed | exact False.elim observed)⟩
    | ret expr =>
      rw [term] at checked
      obtain ⟨fuel, out, ran, observed⟩ := veir_returnTransition_steps (tag := tag) env before expr instruction term
        checked traceBelow invocationBelow rootReserved rootNotTrace dest mapped noArgs
      exact ⟨fuel, out, ran, nonMemoryStepOutcome observed⟩
    | trap =>
      obtain ⟨failed, ran, atTrap⟩ := veir_explicitTrapTransition_steps (tag := tag) env before instruction term
      rw [failed]
      exact ⟨1, _, ran, atTrap⟩

/-- Execute the real lowered activation from a matched compiled cursor.
    The source-fuel induction stops at its result continuation, at a
    semantic trap, or at the first memory event beyond the wire capacity.
    A successful return preserves every other invocation's arena slot. -/
theorem veir_lowerActivation_steps {calls : List Invocation} {p : Program} {setup body : VeIR.Output} {blocks : Blocks}
    {layout : MemoryLayout} {mod : VeIRModule} {trap : VeIRCore.Block}
    {slots first capacity invocation rootResult : Nat} {rootLabel : String} {tag : UInt64}
    (env : ExprEnvironment blocks setup body mod layout slots first capacity trap)
    (phiEnv : PhiEnvironment setup layout slots first mod)
    (accessRuntime : AccessRuntimeAvailable blocks setup layout mod.returnCount slots first capacity body.resumes)
    (verified : p.validate = .ok ()) (slotsFit : body.nextSlot ≤ slots) (reserved : VeIR.memoryResultSlot < first)
    (rootReserved : rootResult < first) (rootNotTrace : rootResult ≠ VeIR.traceCountSlot)
    (dest : VeIRCore.Block) (mapped : blocks[rootLabel]? = some dest) (noArgs : dest.args = [])
    (sourceFuel : Nat) (cfg : SourceConfig) (start : VeIRCore.Frame)
    (tagAt : InvocationTag calls invocation tag)
    (related : ActivationRelated p calls setup body blocks layout slots first capacity invocation rootResult rootLabel cfg start)
    (nonBudget : sourceRun p layout tag sourceFuel cfg ≠ .error "instruction budget exhausted") :
    ∃ fuel out, Steps blocks mod.returnCount start fuel out ∧
      match sourceRun p layout tag sourceFuel cfg with
      | .ok (word, state) => if state.trace.size ≤ capacity then
          ActivationReturned calls setup blocks layout slots first capacity rootResult rootLabel word state out ∧
            ReturnSlotsFramed first rootResult start.state out.state
        else ActivationTrap blocks setup layout slots first capacity out
      | .error _ => ActivationTrap blocks setup layout slots first capacity out := by
  have transition := veir_activationTransition_steps (calls := calls) (tag := tag) (invocation := invocation) env phiEnv accessRuntime verified slotsFit
    reserved rootReserved rootNotTrace dest mapped noArgs
  have bounded : cfg.state.trace.size ≤ capacity := by
    obtain ⟨_, _, _, _, matched⟩ := related
    rw [← matched.sourceEvents, Array.size_map]
    exact matched.events.1
  refine veir_activation_of_sourceStep blocks mod.returnCount capacity sourceFuel
    (fun src target => ActivationRelated p calls setup body blocks layout slots first capacity invocation rootResult rootLabel src target ∧
      ReturnSlotsFramed first rootResult start.state target.state)
    (fun word state target => ActivationReturned calls setup blocks layout slots first capacity rootResult rootLabel word state target ∧
      ReturnSlotsFramed first rootResult start.state target.state)
    (ActivationTrap blocks setup layout slots first capacity) ?_ ?_ ?_ ?_
    cfg start ⟨related, fun _ _ _ _ => rfl⟩ bounded nonBudget
  · intro src next target step matched fits
    obtain ⟨fuel, out, ran, observed⟩ := transition src target tagAt matched.1
    simp only [step, ActivationStepOutcome, ite_eq_left fits] at observed
    exact ⟨fuel, out, ran, observed.1, matched.2.trans observed.2⟩
  · intro src word state target step matched
    obtain ⟨fuel, out, ran, observed⟩ := transition src target tagAt matched.1
    rw [step] at observed
    exact ⟨fuel, out, ran, observed.1, matched.2.trans observed.2⟩
  · intro src msg target step matched
    obtain ⟨fuel, out, ran, observed⟩ := transition src target tagAt matched.1
    rw [step] at observed
    exact ⟨fuel, out, ran, observed⟩
  · intro src next target step matched _ overflow
    obtain ⟨fuel, out, ran, observed⟩ := transition src target tagAt matched.1
    have exceeds : ¬next.state.trace.size ≤ capacity := by omega
    simp only [step, ActivationStepOutcome, ite_eq_right exceeds] at observed
    exact ⟨fuel, out, ran, observed⟩

/-- Specialize the activation simulation to the public BNIL `run` function
    once invocation entry has installed its parameters and active cursor. -/
theorem veir_lowerActivation_run_steps {calls : List Invocation} {p : Program} {setup body : VeIR.Output} {blocks : Blocks}
    {layout : MemoryLayout} {mod : VeIRModule} {trap : VeIRCore.Block}
    {slots first capacity invocation rootResult : Nat} {rootLabel : String}
    (env : ExprEnvironment blocks setup body mod layout slots first capacity trap)
    (phiEnv : PhiEnvironment setup layout slots first mod)
    (accessRuntime : AccessRuntimeAvailable blocks setup layout mod.returnCount slots first capacity body.resumes)
    (verified : p.validate = .ok ()) (validLayout : layout.valid = true)
    (slotsFit : body.nextSlot ≤ slots) (reserved : VeIR.memoryResultSlot < first)
    (rootReserved : rootResult < first) (rootNotTrace : rootResult ≠ VeIR.traceCountSlot)
    (dest : VeIRCore.Block) (mapped : blocks[rootLabel]? = some dest) (noArgs : dest.args = [])
    (call : Invocation) (state : Silmaril.Machine.BNIL.State) (sourceFuel : Nat)
    (source : Silmaril.Machine.BNIL.Frame) (start : VeIRCore.Frame) (entered : entry p call.target call.args = .ok source)
    (tagAt : InvocationTag calls invocation call.tag)
    (related : ActivationRelated p calls setup body blocks layout slots first capacity invocation rootResult rootLabel
      ⟨source, [], state⟩ start)
    (nonBudget : run p layout call.tag call.target call.args state sourceFuel ≠ .error "instruction budget exhausted") :
    ∃ fuel out, Steps blocks mod.returnCount start fuel out ∧
      match run p layout call.tag call.target call.args state sourceFuel with
      | .ok (word, next) => if next.trace.size ≤ capacity then
          ActivationReturned calls setup blocks layout slots first capacity rootResult rootLabel word next out ∧
            ReturnSlotsFramed first rootResult start.state out.state
        else ActivationTrap blocks setup layout slots first capacity out
      | .error _ => ActivationTrap blocks setup layout slots first capacity out := by
  rw [veir_run_eq_sourceRun] at nonBudget ⊢
  simp only [validLayout, ite_true, entered, bind, Except.bind] at nonBudget ⊢
  exact veir_lowerActivation_steps env phiEnv accessRuntime verified slotsFit reserved rootReserved rootNotTrace
    dest mapped noArgs sourceFuel ⟨source, [], state⟩ start tagAt related nonBudget

end Silmaril.Proofs.Machine.BNIL.VeIRSound
