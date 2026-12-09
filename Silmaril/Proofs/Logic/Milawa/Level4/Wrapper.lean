module

public import Silmaril.Logic.Milawa.Level4.Wrapper.Defs
public import Silmaril.Logic.Milawa.Level3.Context.Defs

public section

namespace Silmaril.Milawa.Level4.Wrapper.Proofs

theorem check_iff (ctx : Context) : check ctx = true ↔ Facts ctx := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, and_assoc]
  constructor
  · rintro ⟨axioms, theorems, notArity, equalArity, iffArity, ifArity⟩
    exact ⟨axioms, theorems, notArity, equalArity, iffArity, ifArity⟩
  · rintro ⟨axioms, theorems, notArity, equalArity, iffArity, ifArity⟩
    exact ⟨axioms, theorems, notArity, equalArity, iffArity, ifArity⟩

private theorem inheritedAxioms :
    Level3.requiredAxioms.all (fun f => decide (f ∈ requiredAxioms)) = true := by decide

private theorem inheritedTheorems :
    Level3.requiredTheorems.all (fun f => decide (f ∈ requiredTheorems)) = true := by decide

theorem toLevel3 {ctx : Context} (ready : SourceContext ctx) : Level3.SourceContext ctx := by
  refine ⟨fun f hf => ready.axioms f ?_, fun f hf => ready.theorems f ?_, ?_⟩
  · exact of_decide_eq_true (List.all_eq_true.mp inheritedAxioms f hf)
  · exact of_decide_eq_true (List.all_eq_true.mp inheritedTheorems f hf)
  · intro entry mem
    simp only [Level3.requiredArities, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact beq_iff_eq.mp ready.notArity
    · exact beq_iff_eq.mp ready.equalArity
    · exact beq_iff_eq.mp ready.iffArity
    · exact beq_iff_eq.mp ready.ifArity

end Silmaril.Milawa.Level4.Wrapper.Proofs
