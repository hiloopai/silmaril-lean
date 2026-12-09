module

public import Silmaril.Logic.Milawa.ClauseRules.Level7.Context.Defs
public import Silmaril.Logic.Milawa.Level5.Context.Defs
import Silmaril.Logic.Milawa.Level6.Context.Thms

public section

namespace Silmaril.Milawa.ClauseRules.Level7

theorem Source.splitAxiomGates_subset :
    ∀ f ∈ splitAxiomGates, f ∈ Level6.Source.axiomGates := by
  have checked : splitAxiomGates.all (fun f => decide (f ∈ Level6.Source.axiomGates)) = true :=
    by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using checked

theorem Source.splitTheoremGates_subset :
    ∀ f ∈ splitTheoremGates, f ∈ Level6.Source.theoremGates := by
  have checked : splitTheoremGates.all (fun f => decide (f ∈ Level6.Source.theoremGates)) = true :=
    by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using checked

theorem SourceContext.toLevel6 {ctx : Context} (h : SourceContext ctx) : Level6.SourceContext ctx :=
  ⟨fun f m => h.hasAxiom f (List.mem_append_right _ m),
    fun f m => h.hasTheorem f (List.mem_append_right _ m), h.arities⟩

theorem SourceContext.ofLevel6 {ctx : Context} (h : Level6.SourceContext ctx) : SourceContext ctx :=
  ⟨fun f m => h.hasAxiom f ((List.mem_append.1 m).elim (Source.splitAxiomGates_subset f) id),
    fun f m => h.hasTheorem f ((List.mem_append.1 m).elim (Source.splitTheoremGates_subset f) id),
    h.arities⟩

theorem checkContext_iff (ctx : Context) : checkContext ctx = true ↔ SourceContext ctx :=
  (Level6.checkContext_iff ctx).trans ⟨SourceContext.ofLevel6, SourceContext.toLevel6⟩

theorem SourceContext.toLevel5 {ctx : Context} (h : SourceContext ctx) : Level5.SourceContext ctx :=
  h.toLevel6.toLevel5

theorem checkContext_iff_level6 (ctx : Context) :
    checkContext ctx = true ↔ Level6.checkContext ctx = true :=
  Iff.rfl

end Silmaril.Milawa.ClauseRules.Level7
