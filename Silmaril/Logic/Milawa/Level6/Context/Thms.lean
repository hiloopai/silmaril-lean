module

public import Silmaril.Logic.Milawa.Level6.Context.Defs
public import Silmaril.Logic.Milawa.ClauseRules.Defs

public section

namespace Silmaril.Milawa.Level6

theorem checkContext_iff (ctx : Context) : checkContext ctx = true ↔ SourceContext ctx := by
  simp only [checkContext, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨⟨⟨⟨⟨a,t⟩,n⟩,e⟩,i⟩,f⟩ => ⟨a,t,⟨n,e,i,f⟩⟩,
    fun ⟨a,t,⟨n,e,i,f⟩⟩ => ⟨⟨⟨⟨⟨a,t⟩,n⟩,e⟩,i⟩,f⟩⟩

theorem SourceContext.factorBasis {ctx : Context} (h : SourceContext ctx) :
    ClauseRules.FactorBasis ctx :=
  ⟨⟨h.hasAxiom _ (by decide), h.hasTheorem _ (by decide), h.hasTheorem _ (by decide)⟩,
    h.hasAxiom _ (by decide), h.hasAxiom _ (by decide)⟩

end Silmaril.Milawa.Level6
