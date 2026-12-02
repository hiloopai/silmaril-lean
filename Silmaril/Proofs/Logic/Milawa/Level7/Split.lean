module

public import Silmaril.Logic.Milawa.ClauseRules.Level7.Defs
public import Silmaril.Logic.Milawa.Level6.Context.Defs
import Silmaril.Logic.Milawa.Level6.Context.Thms
import Silmaril.Logic.Milawa.Level6.Thms
import Silmaril.Logic.Milawa.ClauseRules.Frontier.Thms
import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Proofs.Logic.Milawa.Builders.Equality
import Silmaril.Proofs.Logic.Milawa.Level6.Literals
import Silmaril.Proofs.Logic.Milawa.Level6.Split
import Silmaril.Proofs.Logic.Milawa.Level7.Clean
import Silmaril.Proofs.Logic.Milawa.Level7.LiftDerives

public section

namespace Silmaril.Milawa.ClauseRules.Level7.Proofs

open Builders Builders.Proofs Level1
open Level6 (SourceContext)
open Level6.Proofs (checkedFrontier replaceLiteralLaw splitFrontierDerivation)

variable {ctx : Context}

private theorem liftClauseWf (ready : SourceContext ctx) {extras : Extras}
    (wf : TermsOK ctx extras.clause) : TermsOK ctx (liftClause extras) := by
  intro term member
  unfold liftClause at member
  split at member
  · obtain ⟨original, m, rfl⟩ := List.mem_map.1 member
    have d := liftTermDerives ready.factorBasis ready.arities (sourceLimit extras.liftLimit)
      original (wf original (List.mem_reverse.1 m))
    exact (wfEq (derives_wellFormed d)).2
  · exact wf term member

private theorem restoreLiftClause (ready : SourceContext ctx) {extras : Extras}
    (wf : TermsOK ctx extras.clause) (d : ClauseDerives ctx (liftClause extras)) :
    ClauseDerives ctx extras.clause := by
  unfold liftClause at d
  split at d
  · let lift := liftTerm (sourceLimit extras.liftLimit)
    have reverseDerives : ClauseDerives ctx extras.clause.reverse :=
      restoreMappedClause lift (fun t m => replaceLiteralLaw ready
        (liftTermDerives ready.factorBasis ready.arities _ t (wf t (List.mem_reverse.1 m)))) d
    have nonempty : extras.clause ≠ [] := by
      intro empty
      obtain ⟨_, eq, _⟩ := reverseDerives
      simp [empty, clauseFormula] at eq
    exact clauseSubset reverseDerives nonempty wf (fun _ m => List.mem_reverse.1 m)
  · exact d

theorem splitCheckDerives (ready : SourceContext ctx) {method : String}
    {claim : Formula} {children : List Formula} {extras : Option Extras}
    (accepted : check ctx method claim children extras = true)
    (premises : ∀ f ∈ children, Derives ctx f) : Derives ctx claim := by
  cases extras with
  | none => simp [check] at accepted
  | some e =>
    have guard : splitGuard ctx claim children e.clause (residuals e) = true :=
      (Bool.and_eq_true_iff.mp accepted).2
    simp only [splitGuard, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at guard
    obtain ⟨⟨wf, claimEq⟩, ordered⟩ := guard
    have support := splitFrontierDerivation ready (sourceLimit e.splitLimit)
      (liftClause e) [] (liftClauseWf ready wf) (by simp [TermsOK])
    have raw := cleanDerives ready _ support.1 (checkedFrontier ordered premises)
    have liftedClauseDerives : ClauseDerives ctx (liftClause e) := by
      simpa only [List.append_nil] using support.2 raw
    obtain ⟨out, eq, d⟩ := restoreLiftClause ready wf liftedClauseDerives
    rw [claimEq] at eq
    exact Option.some.inj eq ▸ d

universe u

theorem stepDerives {Prior : Type u} {prior : Level6.PriorStep Prior} (inherited : prior.Sound)
    {ctx : Context} (ready : Level6.SourceContext ctx) {method : Level1.Method}
    {claim : Formula} {children : List Formula} {extras : StepExtras Prior}
    (accepted : step prior ctx method claim children extras = true)
    (premises : ∀ f ∈ children, Level1.Derives ctx f) : Level1.Derives ctx claim := by
  unfold step at accepted
  split at accepted
  · cases extras <;> try contradiction
    exact splitCheckDerives ready accepted premises
  · cases extras <;> try contradiction
    exact Level6.step_derives inherited ready accepted premises

end Silmaril.Milawa.ClauseRules.Level7.Proofs
