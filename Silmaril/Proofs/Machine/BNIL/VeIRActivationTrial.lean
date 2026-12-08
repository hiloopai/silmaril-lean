module

public import Silmaril.Proofs.Machine.BNIL.VeIRActivationInvoke
public import Silmaril.Proofs.Machine.BNIL.VeIRActivationSound

public section

namespace Silmaril.Proofs.Machine.BNIL.VeIRSound

open Silmaril.Machine.BNIL VeIRCore

/-- The compiled invocation first writes its trace index and enters its
    actual expanded function, then simulates `BNIL.run` through return or
    the first semantic or capacity trap. -/
theorem veir_compiledInvocation_steps {p : Program} {setup body s t : VeIR.Output} {blocks : Blocks}
    {layout : MemoryLayout} {mod : VeIRModule} {trap access : VeIRCore.Block}
    {slots first capacity index : Nat} {next : String} {call : Invocation} {remaining : List Invocation}
    {src : RunResult} {start : VeIRCore.Frame}
    (env : ExprEnvironment blocks setup body mod layout slots first capacity trap)
    (phiEnv : PhiEnvironment setup layout slots first mod)
    (accessRuntime : AccessRuntime blocks setup layout mod.returnCount slots first capacity body.resumes access)
    (boundary : InvocationsAt blocks setup layout slots first capacity index (call :: remaining) src start)
    (verified : p.validate = .ok ()) (validLayout : layout.valid = true)
    (slotsFit : body.nextSlot ≤ slots) (reserved : VeIR.memoryResultSlot < first)
    (resultReserved : VeIR.firstReturnSlot + index < first)
    (destination : VeIRCore.Block) (mapped : blocks[next]? = some destination) (noArgs : destination.args = [])
    (allocatedFirst : s.firstLocalSlot = first) (pool : ConstantsDeclared s) (frontier : first ≤ s.nextSlot)
    (emitted : (emitInvocation p call index next).run s = .ok ((), t)) (extension : OutputExtends t body)
    (sourceFuel : Nat)
    (nonBudget : run p layout call.tag call.target call.args src.state sourceFuel ≠ .error "instruction budget exhausted") :
    ∃ fuel out, Steps blocks mod.returnCount start fuel out ∧
      match run p layout call.tag call.target call.args src.state sourceFuel with
      | .ok (word, state) => if state.trace.size ≤ capacity then
          ActivationReturned setup blocks layout slots first capacity (VeIR.firstReturnSlot + index) next word state out
        else AtTrap blocks out
      | .error _ => AtTrap blocks out := by
  have invocationBelow := Nat.lt_trans (show VeIR.invocationSlot < VeIR.memoryResultSlot by decide) reserved
  have traceBelow := Nat.lt_trans (show VeIR.traceCountSlot < VeIR.memoryResultSlot by decide) reserved
  have traceNotResult : VeIR.traceCountSlot < VeIR.firstReturnSlot := by decide
  have resultNotTrace : VeIR.firstReturnSlot + index ≠ VeIR.traceCountSlot := by omega
  obtain ⟨source, _, entered, sourceEntry, begins, ready, _⟩ := veir_invokeEntry_steps env boundary verified slotsFit
    invocationBelow traceBelow allocatedFirst pool frontier emitted extension
  obtain ⟨_, out, executed, result⟩ := veir_lowerActivation_run_steps env phiEnv accessRuntime verified validLayout
    slotsFit reserved resultReserved resultNotTrace destination mapped noArgs call src.state sourceFuel
    source entered sourceEntry ready nonBudget
  exact ⟨_, out, begins.trans executed, result⟩

end Silmaril.Proofs.Machine.BNIL.VeIRSound
