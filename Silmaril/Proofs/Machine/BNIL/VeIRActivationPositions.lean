module

public import Silmaril.Proofs.Machine.BNIL.VeIRActivationBranch
public import Silmaril.Proofs.Machine.BNIL.VeIRActivationState
import all Silmaril.Proofs.Machine.BNIL.VeIRActivation

public section

namespace Silmaril.Proofs.Machine.BNIL.VeIRSound

open Silmaril.Machine.BNIL VeIRCore

/-- Entry begins with the first block, which is the first matching label. -/
theorem ActivationEntryPlan.lookupFirst
    {p : Program} {id result : Nat} {ret : String} {ancestors : List Nat} {body : VeIR.Output} {first : Nat}
    {instance_ : VeIR.Instance} {blocks : Blocks} {source : Silmaril.Machine.BNIL.Frame} {opened : VeIR.Output}
    {dest : VeIRCore.Block} (entry : ActivationEntryPlan p id result ret ancestors body first instance_ blocks source opened dest) :
    source.func.blocks.find? (·.label == source.pc) = some entry.activation.sourceEntry := by
  rw [entry.func, entry.label, Array.find?_eq_some_iff_getElem]
  obtain ⟨bound, index⟩ := Array.getElem?_eq_some_iff.mp entry.activation.sourceEntryAt
  exact ⟨beq_self_eq_true _, 0, bound, index, fun j h => (Nat.not_lt_zero j h).elim⟩

/-- Validation forbids phis on function entry, so normalized locals agree
    directly with the initialized parameter slots. -/
theorem ActivationEntryPlan.normalizedLocals
    {p : Program} {id result : Nat} {ret : String} {ancestors : List Nat} {body : VeIR.Output} {first : Nat}
    {instance_ : VeIR.Instance} {blocks : Blocks} {source : Silmaril.Machine.BNIL.Frame} {opened : VeIR.Output}
    {dest : VeIRCore.Block} (entry : ActivationEntryPlan p id result ret ancestors body first instance_ blocks source opened dest)
    (valid : p.validate = .ok ()) :
    sourceBlockLocals source entry.activation.sourceEntry = .ok source.vars := by
  have fnMember := Array.mem_iff_getElem.mpr ⟨id, (Array.getElem?_eq_some_iff.mp entry.activation.sourceFunction).1,
    (Array.getElem?_eq_some_iff.mp entry.activation.sourceFunction).2⟩
  have blockMember := Array.mem_iff_getElem.mpr ⟨0, (Array.getElem?_eq_some_iff.mp entry.activation.sourceEntryAt).1,
    (Array.getElem?_eq_some_iff.mp entry.activation.sourceEntryAt).2⟩
  have checks := (veir_program_validated p valid entry.activation.fn fnMember).2 _ blockMember
  have isFirst : entry.activation.sourceEntry.label = entry.activation.fn.blocks[0]!.label := by
    have elem := (Array.getElem?_eq_some_iff.mp entry.activation.sourceEntryAt).2
    simp only [getElem!_pos entry.activation.fn.blocks (0 : Nat) (Array.getElem?_eq_some_iff.mp entry.activation.sourceEntryAt).1, elem]
  simp only [sourceBlockLocals, entry.index, beq_self_eq_true, ite_true, veir_phiValues_eq_slots, checks.entryPhis isFirst]
  simp [phiSources, Except.map, applyPhiSlots, pure, Except.pure]

/-- Source phi entry changes slot contents without changing their number. -/
theorem applyPhiSlots_size (vars : Array (Option UInt64)) (pairs : List (Nat × Nat))
    (initial : Array (Option UInt64)) : (applyPhiSlots vars pairs initial).size = initial.size := by
  induction pairs generalizing initial with
  | nil => rfl
  | cons pair pairs ih =>
    change (applyPhiSlots vars pairs (initial.set! pair.1 vars[pair.2]!)).size = _
    rw [ih]
    simp

/-- The jump resets the instruction position to the compiled entry of the
    actual branch destination. -/
def ActivationPosition.jump {p : Program} {body : VeIR.Output} {blocks : Blocks} {first : Nat}
    {cfg : SourceConfig} (position : ActivationPosition p body blocks first cfg.frame)
    {pc count : Nat} (vars : Array (Option UInt64)) (size : vars.size = position.plan.fn.locals)
    (branch : BranchEntry position.plan.fn position.plan.site cfg.frame.pc pc blocks first count)
    (block : ActivationBlockPlan position.plan blocks branch.source) :
    ActivationPosition p body blocks first (sourceJump cfg vars pc).frame where
  id := position.id
  result := position.result
  ret := position.ret
  ancestors := position.ancestors
  instance_ := position.instance_
  plan := position.plan
  block := branch.source
  blockPlan := block
  output := block.opened
  func := position.func
  lookup := by change cfg.frame.func.blocks.find? (·.label == pc) = _; rw [position.func]; exact branch.found
  localCount := size
  cursor := veir_activationCursor_entry p position.id position.instance_.base position.plan.bodyDepth
    position.ancestors branch.source block.opened

end Silmaril.Proofs.Machine.BNIL.VeIRSound
