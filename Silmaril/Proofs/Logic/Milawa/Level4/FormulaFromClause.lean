module

public import Silmaril.Logic.Milawa.Level4.FormulaFromClause.Defs
import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Proofs.Logic.Milawa.Level4.ClauseRuleSupport
import Silmaril.Proofs.Logic.Milawa.Level4.Propositional

public section

namespace Silmaril.Milawa.Level4.FormulaFromClause.Proofs

open AuxSplit (ifTerm literal)
open Formula (pequal por pnot)
open Level1 (Derives)
open Level4.Proofs.ClauseRuleSupport
open Level4.Proofs.Propositional

theorem sourceOk_iff (method : String) (claim : Formula) (premises : List Formula)
    (extrasNil : Bool) :
    sourceOk method claim premises extrasNil = true ↔ SourceGuard method claim premises extrasNil := by
  simp [sourceOk, SourceGuard, and_assoc]

variable {ctx : Context}
local notation "qnil" => Term.quote Object.nil
local notation "qt" => Term.quote Object.truth

private theorem assocRev {a b c : Formula} (h : Derives ctx (por (por a b) c)) :
    Derives ctx (por a (por b c)) :=
  commute (assoc (commute (assoc (commute h))))

private theorem contractRight {p a : Formula} (h : Derives ctx (por p (por a a))) :
    Derives ctx (por p a) :=
  contract (assoc (expandWf (sideWf h) (commute (assoc h))))

private theorem merge {a b goal : Formula} (ha : Derives ctx (por (pnot a) goal))
    (hb : Derives ctx (por (pnot b) goal)) : Derives ctx (por (pnot (por a b)) goal) := by
  have wf : (por a b).wellFormed ctx.hasArity = true := porOk (sideWf (p := pnot a) ha) (sideWf (p := pnot b) hb)
  have base : Derives ctx (por (pnot (por a b)) (por a b)) := schema wf (formulaSyntax wf)
  have first := cut (assocRev (commute base)) ha
  have second := cut (assocRev first) hb
  exact contractRight (assocRev second)

private theorem extendRight {a b f : Formula} (wb : b.wellFormed ctx.hasArity = true)
    (h : Derives ctx (por a f)) : Derives ctx (por (por a b) f) :=
  assoc (commute (assoc (expandWf wb (commute h))))

private theorem doubleNegationLeft {a b : Formula} (h : Derives ctx (por a b)) :
    Derives ctx (por (pnot (pnot a)) b) := by
  have wf : (pnot a).wellFormed ctx.hasArity = true := sideWf (p := a) h
  exact commute (cut h (commute (schema wf (formulaSyntax wf))))

private theorem ifParts {a b c : Term} (wf : TermOk ctx (ifTerm ⟨a,b,c⟩)) :
    TermOk ctx a ∧ TermOk ctx b ∧ TermOk ctx c := by
  have ⟨wa, rest⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp wf).2
  have ⟨wb, last⟩ := Bool.and_eq_true_iff.mp rest
  exact ⟨wa, wb, (Bool.and_eq_true_iff.mp last).1⟩

private theorem equalParts {a b : Term} (wf : TermOk ctx (.call "EQUAL" (.cons a (.cons b .nil)))) :
    TermOk ctx a ∧ TermOk ctx b := by
  have ⟨wa, rest⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp wf).2
  exact ⟨wa, (Bool.and_eq_true_iff.mp rest).1⟩

/-- Prove both polarities by recursion on the formula. The compiled term's
arity check supplies the checks on every term used in the derivation. -/
private theorem compileDerives (facts : Wrapper.Facts ctx) (f : Formula)
    (wf : TermOk ctx (compileFormula f)) :
    Derives ctx (por (pnot f) (pequal (compileFormula f) qt)) ∧
    Derives ctx (por f (pequal (compileFormula f) qnil)) := by
  induction f with
  | pequal a b =>
    obtain ⟨wa, wb⟩ := equalParts wf
    exact ⟨equalWhenSame facts wa wb, equalWhenDiff facts wa wb⟩
  | pnot f ih =>
    have ⟨testWf, yesWf, noWf⟩ := ifParts (a := compileFormula f) (b := qnil) (c := qt) wf
    have ⟨positive, negative⟩ := ih testWf
    have truth := usePositive negative (ifWhenNil facts (b := ⟨compileFormula f, qnil, qt⟩) testWf yesWf noWf)
    have falsehood := useNegative (usePositive positive (notBoth facts testWf))
      (ifWhenNotNil facts (b := ⟨compileFormula f, qnil, qt⟩) testWf yesWf noWf)
    exact ⟨doubleNegationLeft truth, falsehood⟩
  | por a b ihA ihB =>
    have ⟨wa, wt, wb⟩ := ifParts (a := compileFormula a) (b := qt) (c := compileFormula b) wf
    have ⟨aTrue, aFalse⟩ := ihA wa
    have ⟨bTrue, bFalse⟩ := ihB wb
    have fromA := useNegative (usePositive aTrue (notBoth facts wa)) (ifWhenNotNil facts (b := ⟨compileFormula a, qt, compileFormula b⟩) wa wt wb)
    have fromB := usePositive (symmetry facts bTrue) (ifWhenSame facts (b := ⟨compileFormula a, qt, compileFormula b⟩) wa wt wb)
    have falseA := usePositive aFalse (ifWhenNil facts (b := ⟨compileFormula a, qt, compileFormula b⟩) wa wt wb)
    have left := extendRight (sideWf bFalse) falseA
    have right := assoc (expandWf (sideWf aFalse) bFalse)
    exact ⟨merge fromA fromB, transitivity facts left right⟩

theorem derives {method : String} {claim : Formula} {premises : List Formula} {extrasNil : Bool}
    (facts : Wrapper.Facts ctx) (accepted : sourceOk method claim premises extrasNil = true)
    (children : ∀ f ∈ premises, Derives ctx f) : Derives ctx claim := by
  obtain ⟨_, _, rfl⟩ := (sourceOk_iff method claim premises extrasNil).mp accepted
  have compiled := children (compiledClause claim) (by simp)
  have wf := (Bool.and_eq_true_iff.mp (Level1.derives_wellFormed compiled)).1
  exact applyNegative compiled (commute (compileDerives facts claim wf).2)

end Silmaril.Milawa.Level4.FormulaFromClause.Proofs
