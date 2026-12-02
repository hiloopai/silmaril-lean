module

public import Silmaril.Logic.Milawa.Level6.Context.Defs

/-! Memberships in ACL2 8.7's `@obligations level7.step-okp`. -/

@[expose] public section

namespace Silmaril.Milawa.ClauseRules.Level7

namespace Source

open Level6.Source

/-- Transitive axiom references of the new `clause.split-bldr` branch. -/
def splitAxiomGates : List Formula :=
  [equalWhenSame, Builders.Source.ifNil, Builders.Source.ifNotNil,
    Builders.Source.reflexivity, definitionOfNot]

/-- Transitive theorem references of the new `clause.split-bldr` branch. -/
def splitTheoremGates : List Formula :=
  [casesLemma, auxSplit true, auxSplit false,
    standardizeNil "EQUAL" true, standardizeNil "EQUAL" false,
    standardizeNil "IFF" true, standardizeNil "IFF" false,
    Builders.Source.symmetry, ifReduxNil, iffFromPequal, iffTWhenNil, iffTWhenNotNil,
    notOfNotUnderIff, notTOrNotNil, notWhenNil, equalReflexivity, iffReflexivity,
    neqSubstitution, iffTransitivity, Builders.Source.transitivity]

/-- Membership in the concatenation agrees with membership after source
duplicate removal. -/
def axiomGates : List Formula := splitAxiomGates ++ Level6.Source.axiomGates

def theoremGates : List Formula := splitTheoremGates ++ Level6.Source.theoremGates

end Source

/-- The typed arity table supplies the map shape. Its first bindings and both
source obligation branches determine context acceptance. -/
structure SourceContext (ctx : Context) : Prop where
  hasAxiom : ∀ f ∈ Source.axiomGates, f ∈ ctx.axioms
  hasTheorem : ∀ f ∈ Source.theoremGates, f ∈ ctx.theorems
  arities : Builders.NormalArities ctx

/-- The split branch's obligations already occur in Level 6's tables, so
the executable Level 7 gate visits those tables once. -/
def checkContext (ctx : Context) : Bool := Level6.checkContext ctx

end Silmaril.Milawa.ClauseRules.Level7
