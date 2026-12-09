module

public import Silmaril.Logic.Milawa.Level4.Wrapper.Defs
public import Silmaril.Logic.Milawa.Level5.Context.Defs
import Silmaril.Logic.Milawa.Level4.Wrapper.Thms
import Silmaril.Proofs.Logic.Milawa.Level5.Context

public section

namespace Silmaril.Milawa.Level5.Proofs

open Level4.Wrapper (requiredAxioms requiredTheorems)

private theorem subset_of_all {xs ys : List Formula} (h : xs.all (fun f => decide (f ∈ ys)) = true) :
    xs ⊆ ys :=
  fun _ hf => of_decide_eq_true (List.all_eq_true.mp h _ hf)

theorem toLevel4 {ctx : Context} (ready : SourceContext ctx) : Level4.SourceContext ctx := by
  have axioms : requiredAxioms ⊆ Source.axioms := subset_of_all (by decide)
  have theorems : requiredTheorems ⊆ Source.theorems := subset_of_all (by decide)
  exact ⟨fun f hf => ready.axioms f (axioms hf), fun f hf => ready.theorems f (theorems hf),
    ready.notArity, ready.equalArity, ready.iffArity, ready.ifArity⟩

theorem checkContext_iff {ctx : Context} : checkContext ctx = true ↔ SourceContext ctx := by
  refine ⟨admitted, fun h => ?_⟩
  simp only [checkContext, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨h.notArity, h.equalArity⟩, h.iffArity⟩, h.ifArity⟩, h.axioms⟩, h.theorems⟩

theorem checkContext_iff_level4 {ctx : Context} :
    checkContext ctx = true ↔
      Level4.checkContext ctx = true ∧ ∀ f ∈ Source.addedTheorems, f ∈ ctx.theorems := by
  rw [checkContext_iff, Level4.checkContext_iff]
  constructor
  · intro ready
    have added : Source.addedTheorems ⊆ Source.theorems := subset_of_all (by decide)
    exact ⟨toLevel4 ready, fun f hf => ready.theorems f (added hf)⟩
  · rintro ⟨ready, added⟩
    have axioms : Source.axioms ⊆ requiredAxioms := subset_of_all (by decide)
    have theorems : Source.theorems ⊆ requiredTheorems ++ Source.addedTheorems :=
      subset_of_all (by decide)
    refine ⟨ready.notArity, ready.equalArity, ready.iffArity, ready.ifArity,
      fun f hf => ready.axioms f (axioms hf), fun f hf => ?_⟩
    rcases List.mem_append.mp (theorems hf) with inherited | new
    · exact ready.theorems f inherited
    · exact added f new

end Silmaril.Milawa.Level5.Proofs
