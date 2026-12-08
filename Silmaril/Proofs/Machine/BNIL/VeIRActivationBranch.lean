module

public import Silmaril.Proofs.Machine.BNIL.VeIRActivationControl
public import Silmaril.Proofs.Machine.BNIL.VeIRActivationValidation
import all Silmaril.Proofs.Machine.BNIL.VeIRActivation

public section

namespace Silmaril.Proofs.Machine.BNIL.VeIRSound

open Silmaril.Machine.BNIL VeIRCore

private theorem phiSources_checked (locals prev : Nat) (phis : List Phi)
    (finds : ∀ phi ∈ phis, ∃ pair ∈ phi.incoming, pair.1 = prev)
    (destination : ∀ phi ∈ phis, phi.dst < locals)
    (incoming : ∀ phi ∈ phis, ∀ pair ∈ phi.incoming, pair.2 < locals) :
    ∃ pairs, phiSources (some prev) phis = .ok pairs ∧ pairs.map Prod.fst = phis.map (·.dst) ∧
      ∀ pair ∈ pairs, pair.1 < locals ∧ pair.2 < locals := by
  induction phis with
  | nil => exact ⟨[], rfl, rfl, by simp⟩
  | cons phi rest ih =>
    obtain ⟨pairs, remaining, dests, bounded⟩ := ih
      (fun p h => finds p (List.mem_cons_of_mem _ h))
      (fun p h => destination p (List.mem_cons_of_mem _ h))
      (fun p h => incoming p (List.mem_cons_of_mem _ h))
    cases found : phi.incoming.find? (·.1 == prev) with
    | none =>
      obtain ⟨pair, member, label⟩ := finds phi List.mem_cons_self
      exact (List.find?_eq_none.mp found pair member (beq_iff_eq.mpr label)).elim
    | some pair =>
      have member := List.mem_of_find?_eq_some found
      refine ⟨(phi.dst, pair.2) :: pairs, ?_, by simp [dests], ?_⟩
      · simp only [phiSources, List.mapM_cons, phiSource, found, pure_bind]
        change (phiSources (some prev) rest >>= _) = _
        rw [remaining]
        rfl
      · intro item inResult
        rcases List.mem_cons.mp inResult with rfl | tail
        · exact ⟨destination phi List.mem_cons_self, incoming phi List.mem_cons_self pair member⟩
        · exact bounded item tail

/-- Recover the actual label, source phi plan, and emitted block cursor for
    any validated successor. This is enough to apply the edge simulation. -/
theorem veir_validated_branch_entry {p : Program} {id result : Nat} {ret : String} {ancestors : List Nat}
    {setup body : VeIR.Output} {first : Nat} {instance_ : VeIR.Instance} {mod : VeIRModule} {blocks : Blocks}
    (assembly : BodyAssembly setup body mod blocks) (plan : ActivationPlan p id result ret ancestors body first instance_)
    (validated : p.validate = .ok ()) (prev : Silmaril.Machine.BNIL.Block) (member : prev ∈ plan.fn.blocks)
    (pc : Nat) (edge : pc ∈ prev.term.successors) :
    ∃ (branch : BranchEntry plan.fn plan.site prev.label pc blocks first plan.fn.locals)
      (block : ActivationBlockPlan plan blocks branch.source),
      branch.output = block.opened ∧ branch.targetBlock = block.target := by
  have fnMember : plan.fn ∈ p.functions := Array.mem_iff_getElem.mpr
    ⟨id, (Array.getElem?_eq_some_iff.mp plan.sourceFunction).1, (Array.getElem?_eq_some_iff.mp plan.sourceFunction).2⟩
  obtain ⟨_, allBlocks⟩ := veir_program_validated p validated plan.fn fnMember
  obtain ⟨source, inList, label⟩ := List.mem_map.mp ((allBlocks prev member).successorLabels pc edge)
  cases lookup : plan.fn.blocks.find? (·.label == pc) with
  | none =>
    rw [← Array.find?_toList] at lookup
    exact (List.find?_eq_none.mp lookup source inList (beq_iff_eq.mpr label)).elim
  | some dst =>
    obtain ⟨matchesLabel, i, iBound, atIndex, _⟩ := Array.find?_eq_some_iff_getElem.mp lookup
    have found : plan.fn.blocks[i]? = some dst := Array.getElem?_eq_some_iff.mpr ⟨iBound, atIndex⟩
    have dstMember := Array.mem_iff_getElem.mpr ⟨i, iBound, atIndex⟩
    have dstLabel : dst.label = pc := beq_iff_eq.mp matchesLabel
    have checks := allBlocks dst dstMember
    obtain ⟨pairs, sources, destinations, bounded⟩ := phiSources_checked plan.fn.locals prev.label dst.phis
      (fun phi h => checks.predecessors phi h prev member (dstLabel.symm ▸ edge)) checks.destinationSlots checks.incomingSlots
    obtain ⟨block⟩ := veir_activationBlockPlan assembly plan i dst found
    refine ⟨⟨⟨dst, block.target, pairs, lookup, dstLabel ▸ block.mapped, block.noArgs,
      sources, destinations.symm ▸ checks.destinations, bounded⟩,
      block.opened, block.point, block.openBlock, block.constants, block.firstSlot, block.emptyCache⟩, block, rfl, rfl⟩

end Silmaril.Proofs.Machine.BNIL.VeIRSound
