module

public import Silmaril.Logic.Milawa.Level11.Fertilize.Defs
public import Silmaril.Logic.Milawa.Level11.Cleanup.Clause
import Silmaril.Proofs.Logic.Milawa.Level11.Fertilize.ClauseTransport

public section

namespace Silmaril.Milawa.Level11.Fertilize

/-- A checked implication from the exact replacement clause to the
original clause under the supplied disjunct. -/
structure ReplacementTransport {ctx : Context} (target replacement : ArityTerm ctx)
    (p : ArityFormula ctx) (original : ArityClause ctx) where
  changed : ArityClause ctx
  exactTerms : changed.terms = original.terms.map (replaceTerm target.val replacement.val)
  implication : Proof (changed.formula.neg.disj (p.disj original.formula))

@[noinline] def replacementTransport {ctx : Context} (facts : TransportFacts ctx)
    (target replacement : ArityTerm ctx) (p : ArityFormula ctx)
    (equality : Proof (p.disj (ArityFormula.eq target replacement))) (original : ArityClause ctx) :
    ReplacementTransport target replacement p original :=
  let result := Proofs.clauseTransport facts target replacement equality original original (fun _ h => h)
  ⟨result.changed, result.exactTerms, result.implication⟩

/-- Reverse a meta-equality under its existing disjunct using the exact
source commutativity theorem entry. -/
def commuteEquality {ctx : Context} (facts : TransportFacts ctx)
    (a b : ArityTerm ctx) (p : ArityFormula ctx)
    (proof : Proof (p.disj (ArityFormula.eq a b))) : Proof (p.disj (ArityFormula.eq b a)) :=
  Proof.disjoinedMp proof (Proof.expand p (Proofs.equalityComm facts a b))

end Silmaril.Milawa.Level11.Fertilize
