module

public import Silmaril.Logic.Milawa.Level11.Split.Defs
public import Silmaril.Logic.Milawa.ClauseRules.Level7.Defs

/-! Executable split tactic guards with the landed Level 7 clause construction. -/

@[expose] public section

namespace Silmaril.Milawa.Level11.Split

namespace Level7Adapter

abbrev Lower := ClauseRules.Level7.Extras

def lowerExtras (options : Options) (clause : Clause) : Lower :=
  ⟨options.lift, options.liftLimit, options.splitLimit, clause⟩

/-- The frontier and cleaner are the same as in the Level 7 checker.
The tactic also observes whether any of the passes changed the clause list. -/
def construction : Construction := fun options clause =>
  let extras := lowerExtras options clause
  let lifted := ClauseRules.Level7.liftClause extras
  let raw := ClauseRules.splitFrontier (ClauseRules.Level7.sourceLimit extras.splitLimit) lifted []
  let cleaned := ClauseRules.cleanFrontier raw
  ⟨progress options clause lifted raw cleaned, cleaned⟩

def firstOk (extras : FirstExtras) (old current : Goals) : Bool :=
  firstSourceOk construction extras old current

def allOk (extras : AllExtras) (old current : Goals) : Bool :=
  allSourceOk construction extras old current

/-- Local memberships of each source tactic compiler and its four builder arities. -/
structure SourceFacts (ctx : Context) : Prop where
  axioms : ∀ f ∈ ClauseRules.Level7.Source.splitAxiomGates, f ∈ ctx.axioms
  theorems : ∀ f ∈ ClauseRules.Level7.Source.splitTheoremGates, f ∈ ctx.theorems
  arities : Builders.NormalArities ctx

/-- A Level 7 split instance for the exact ordered child appeals, together with
a checked parent for its conclusion in the same context. -/
structure RowWitness (ctx : Context) (options : Options) (clause : Clause)
    (children : List Level1.Appeal) (parent : Level1.Appeal) : Prop where
  guard : ClauseRules.Level7.check ctx "CLAUSE.SPLIT-BLDR" parent.claim
    (children.map Level1.Appeal.claim) (some (lowerExtras options clause)) = true
  childrenChecked : Level1.Appeal.checkForest ctx children = true
  parentChecked : parent.checkTree ctx = true

end Level7Adapter
end Silmaril.Milawa.Level11.Split
