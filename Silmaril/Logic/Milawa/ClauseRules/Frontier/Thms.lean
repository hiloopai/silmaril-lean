module

public import Silmaril.Logic.Milawa.ClauseRules.Frontier.Defs
import Silmaril.Proofs.Logic.Milawa.ClauseRules.Frontier
import Silmaril.Proofs.Logic.Milawa.ClauseRules.Split

public section

namespace Silmaril.Milawa.ClauseRules

/-- The positive default sequence moves the original literals into done.
Its single child derives the claim by reversing the leaf order. -/
theorem simpleSplit_default_derives {ctx : Context} {claim : Formula} {children : List Formula}
    {clause : List Term}
    (accepted : simpleSplitCheck ctx "CLAUSE.SIMPLE-SPLIT-BLDR" claim children (some clause) = true)
    (defaults : ∀ term ∈ clause, negativeGuts term = none ∧ ifParts term = none)
    (premises : ∀ f ∈ children, Level1.Derives ctx f) : Level1.Derives ctx claim :=
  Proofs.simpleSplitDefault accepted defaults premises

/-- The zero-budget top-level case has the unchanged input clause as its single child. -/
theorem simpleLimsplit_zero_derives {ctx : Context} {claim : Formula} {children : List Formula}
    {clause : List Term}
    (accepted : simpleLimsplitCheck ctx "CLAUSE.SIMPLE-LIMSPLIT-BLDR" claim children
      (some ⟨clause, 0⟩) = true)
    (premises : ∀ f ∈ children, Level1.Derives ctx f) : Level1.Derives ctx claim :=
  Proofs.simpleLimsplitZero accepted premises

section

open Builders Level1

local infixr:55 " ⋎ " => Formula.por

variable {ctx : Context}

theorem termsCons {a : Term} {l : List Term} (wa : TermOK ctx a) (wl : TermsOK ctx l) :
    TermsOK ctx (a :: l) :=
  Proofs.termsCons wa wl

theorem termsAppend {l r : List Term} (wl : TermsOK ctx l) (wr : TermsOK ctx r) :
    TermsOK ctx (l ++ r) :=
  Proofs.termsAppend wl wr

theorem clauseTree {clause : List Term} {f : Formula}
    (h : clauseFormula clause = some f) :
    ∃ tree : Disjunction, tree.formula = f ∧ tree.leaves = clause.map literal :=
  Proofs.clauseTree h

theorem fromTree {source : Disjunction} (proof : Derives ctx source.formula)
    {target : List Term} (nonempty : target ≠ []) (wf : TermsOK ctx target)
    (subset : ∀ f ∈ source.leaves, f ∈ target.map literal) : ClauseDerives ctx target :=
  Proofs.fromTree proof nonempty wf subset

theorem clauseSubset {source target : List Term} (d : ClauseDerives ctx source)
    (nonempty : target ≠ []) (wf : TermsOK ctx target)
    (subset : ∀ t ∈ source, t ∈ target) : ClauseDerives ctx target :=
  Proofs.clauseSubset d nonempty wf subset

theorem fromLiteral {a : Term} (d : Derives ctx (literal a))
    {target : List Term} (wf : TermsOK ctx target) (mem : a ∈ target) :
    ClauseDerives ctx target :=
  Proofs.fromLiteral d wf mem

theorem fromPair {a b : Term} (d : Derives ctx (literal a ⋎ literal b))
    {target : List Term} (wf : TermsOK ctx target) (ha : a ∈ target) (hb : b ∈ target) :
    ClauseDerives ctx target :=
  Proofs.fromPair d wf ha hb

/-- Restore each original literal using its checked implication from the mapped literal. -/
theorem restoreMappedClause (change : Term → Term) {clause : List Term}
    (laws : ∀ term ∈ clause, Derives ctx (.por (.pequal (change term) nilTerm) (literal term)))
    (d : ClauseDerives ctx (clause.map change)) : ClauseDerives ctx clause :=
  Proofs.restoreMappedClause change laws d

end

end Silmaril.Milawa.ClauseRules
