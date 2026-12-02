module

public import Silmaril.Logic.Milawa.Level8.Witness.Defs
public import Silmaril.Logic.Milawa.Level8.EqTrace.Thms
import Silmaril.Logic.Milawa.Level8.TraceStep.Thms
import all Silmaril.Logic.Milawa.Level8.Witness.Defs

public section

namespace Silmaril.Milawa.Level8.Proofs
set_option backward.isDefEq.respectTransparency false

theorem assumptions_facts_of_guard {ctx : Context} (live : Level6.SourceContext ctx)
    {h : TraceHeader} {extras : EqTrace.Tree} (guard : (Trace.assumptions h extras).guard ctx = true) :
    AssumptionsFacts ctx h extras := by
  have valid : h.atbl ctx = true ∧ extras.ends = h.reversedEndpoints ∧
      EqTrace.sourceGuard ctx h.box extras = true := by
    simpa only [Trace.guard, Bool.and_eq_true, beq_iff_eq, and_assoc] using guard
  obtain ⟨header, same, source⟩ := valid
  have headerWF := Bool.and_eq_true_iff.mp header
  obtain ⟨wb, wl⟩ := Bool.and_eq_true_iff.mp headerWF.1
  have wr := headerWF.2
  intro recipe built
  unfold assumptionsRecipe at built
  rw [dite_eq_left same] at built
  cases hc : EqTrace.compileTree h.box extras with
  | none => simp [hc, bind, Option.bind] at built
  | some related =>
    simp only [hc, bind, Option.bind, pure, Option.some.injEq] at built
    subst recipe
    apply EqTrace.swap_relation_inputs live h.iffp (hypbox_formed wb) wr wl
    exact (EqTrace.Recipe.inputsOk_cast ctx (congrArg (·.formula h.box) same) related).trans
      (EqTrace.compile_tree_inputs live source hc)

theorem ccstep_contradiction_facts_of_guard {ctx : Context} (live : Level6.SourceContext ctx)
    {term : Term} {box : Hypbox} {extras : EqTrace.Tree}
    (guard : (CcStep.mk term box (.contradiction extras)).guard ctx = true) :
    CcStepContradictionFacts ctx box extras := by
  obtain ⟨⟨_, wb⟩, valid, _⟩ : (termAtbl ctx term = true ∧ box.atbl ctx = true) ∧
      extras.guard ctx box = true ∧ EqTrace.contradictionGuard extras.ends = true := by
    simpa only [CcStep.guard, Bool.and_eq_true] using guard
  have source : EqTrace.sourceGuard ctx box extras = true := Bool.and_eq_true_iff.mpr ⟨wb, valid⟩
  unfold CcStepContradictionFacts
  intro goal recipe built
  cases hc : EqTrace.compileTree box extras with
  | none => simp [ccstepRefutation, hc, bind, Option.bind] at built
  | some related =>
    exact EqTrace.refute_relation_inputs live source (EqTrace.compile_tree_inputs live source hc)
      (by simpa [ccstepRefutation, hc, bind, Option.bind] using built)

end Silmaril.Milawa.Level8.Proofs
