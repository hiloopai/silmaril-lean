module

public import Silmaril.Logic.Milawa.Level6.Context.Defs
public import Silmaril.Logic.Milawa.ClauseRules.Defs
public import Silmaril.Logic.Milawa.Level5.Context.Defs
import Silmaril.Logic.Milawa.Level5.Thms
import Silmaril.Proofs.Logic.Milawa.Level6.Context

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

theorem SourceContext.toLevel5 {ctx : Context} (h : SourceContext ctx) :
    Level5.SourceContext ctx :=
  Proofs.toLevel5 h

theorem checkContext_iff_level5 {ctx : Context} :
    checkContext ctx = true ↔
      Level5.checkContext ctx = true ∧ Source.notOfNotUnderIff ∈ ctx.theorems := by
  rw [checkContext_iff, Level5.checkContext_iff]
  exact ⟨fun h => ⟨h.toLevel5, Proofs.addedTheorem h⟩, fun ⟨h, m⟩ => Proofs.ofLevel5 h m⟩

end Silmaril.Milawa.Level6
