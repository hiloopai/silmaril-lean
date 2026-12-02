module

public import Silmaril.Logic.Milawa.Level3.Context.Defs

public section

namespace Silmaril.Milawa.Level3.Proofs

theorem checkContext_iff (ctx : Context) :
    checkContext ctx = true ↔ SourceContext ctx := by
  simp only [checkContext, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Context.hasArity, beq_iff_eq]
  exact ⟨fun ⟨⟨ax, th⟩, ar⟩ => ⟨ax, th, fun ⟨n, k⟩ h => ar (n, k) h⟩,
    fun h => ⟨⟨h.axioms, h.theorems⟩, fun ⟨n, k⟩ m => h.arities (n, k) m⟩⟩

end Silmaril.Milawa.Level3.Proofs
