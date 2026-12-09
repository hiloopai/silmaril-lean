module

public import Silmaril.Logic.Milawa.Level8.RewriteIf.Defs
public import Silmaril.Logic.Milawa.Level8.TraceStep.Defs
import Silmaril.Proofs.Logic.Milawa.Level8.RewriteIf

public section

namespace Silmaril.Milawa.Level8.RewriteIf

theorem Step.guard_target {ctx : Context} {step : Step} (guard : step.sourceGuard ctx = true) :
    step.target.atbl ctx = true := by
  simp only [Step.sourceGuard, Bool.and_eq_true, and_assoc] at guard
  exact guard.1

theorem normalize_accepted {ctx : Context} {box : Hypbox} {term : Term} {f : Formula}
    {proof : Level1.Appeal}
    (premise : Level1.level.Accepts ctx proof (under (prepend term box).formula f)) :
    ∃ p, normalize ctx box term f proof = some p ∧
      Level1.level.Accepts ctx p (under box.formula (.por (literal term) f)) :=
  Proofs.normalize_accepted premise

/-- Lower the exact source result from checked arms and, when supplied by
the source tag, the first checked test child. -/
theorem Step.compile_accepted {ctx : Context} {step : Step} {test : Option Level1.Appeal}
    {yes no : Level1.Appeal} (guard : step.sourceGuard ctx = true) (arity : TraceArities ctx)
    (facts : step.Facts ctx) (givenTest : step.TestProof ctx test)
    (givenYes : Level1.level.Accepts ctx yes step.yes.formula)
    (givenNo : Level1.level.Accepts ctx no step.no.formula) :
    ∃ proof, step.compile ctx test yes no = some proof ∧ Level1.level.Accepts ctx proof step.target.formula :=
  Proofs.compile_accepted guard arity facts givenTest givenYes givenNo

end Silmaril.Milawa.Level8.RewriteIf
