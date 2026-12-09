module

public import Silmaril.Logic.Milawa.Level6.Defs
public import Silmaril.Logic.Milawa.Level6.Context.Thms
import Silmaril.Proofs.Logic.Milawa.Level6.Split
import Silmaril.Proofs.Logic.Milawa.Level6.Checker
import Silmaril.Logic.Milawa.Level1.Thms

public section

namespace Silmaril.Milawa.Level6

open ClauseRules Builders

theorem simpleSplitCheck_iff {ctx : Context} {method : String} {claim : Formula}
    {children : List Formula} {extras : Option (List Term)} :
    simpleSplitCheck ctx method claim children extras = true ↔
      method = "CLAUSE.SIMPLE-SPLIT-BLDR" ∧ ∃ clause, extras = some clause ∧
        (∀ term ∈ clause, TermOK ctx term) ∧ clauseFormula clause = some claim ∧
        frontierFormulas (splitFrontier none clause []) = some children := by
  cases extras <;>
    simp [simpleSplitCheck, splitGuard, List.all_eq_true, and_assoc]

theorem simpleLimsplitCheck_iff {ctx : Context} {method : String} {claim : Formula}
    {children : List Formula} {extras : Option LimitedExtras} :
    simpleLimsplitCheck ctx method claim children extras = true ↔
      method = "CLAUSE.SIMPLE-LIMSPLIT-BLDR" ∧ ∃ e, extras = some e ∧
        (∀ term ∈ e.clause, TermOK ctx term) ∧ clauseFormula e.clause = some claim ∧
        frontierFormulas (splitFrontier (some e.limit) e.clause []) = some children := by
  cases extras <;>
    simp [simpleLimsplitCheck, splitGuard, List.all_eq_true, and_assoc]

theorem simpleSplit_derives {ctx : Context} (ready : SourceContext ctx) {method : String}
    {claim : Formula} {children : List Formula} {extras : Option (List Term)}
    (accepted : simpleSplitCheck ctx method claim children extras = true)
    (proofs : ∀ f ∈ children, Level1.Derives ctx f) : Level1.Derives ctx claim :=
  Proofs.simpleSplitDerives ready accepted proofs

theorem simpleLimsplit_derives {ctx : Context} (ready : SourceContext ctx) {method : String}
    {claim : Formula} {children : List Formula} {extras : Option LimitedExtras}
    (accepted : simpleLimsplitCheck ctx method claim children extras = true)
    (proofs : ∀ f ∈ children, Level1.Derives ctx f) : Level1.Derives ctx claim :=
  Proofs.simpleLimsplitDerives ready accepted proofs

theorem step_inherited {ctx : Context} {method : Level1.Method} {claim : Formula}
    {children : List Formula} {extras : Level5.Extras}
    (simple : method ≠ .unsupported "CLAUSE.SIMPLE-SPLIT-BLDR")
    (limited : method ≠ .unsupported "CLAUSE.SIMPLE-LIMSPLIT-BLDR")
    (factor : method ≠ .unsupported "CLAUSE.FACTOR-BLDR") :
    step ctx method claim children (.inherited extras) =
      Level5.step ctx method claim children extras := by
  unfold step
  split <;> simp_all

theorem step_derives {ctx : Context} (ready : SourceContext ctx) {method : Level1.Method}
    {claim : Formula} {children : List Formula} {extras : Extras}
    (accepted : step ctx method claim children extras = true)
    (proofs : ∀ f ∈ children, Level1.Derives ctx f) : Level1.Derives ctx claim :=
  Proofs.stepDerives ready accepted proofs

theorem proofp_iff {ctx : Context} {appeal : Appeal} :
    proofp ctx appeal = true ↔ SourceContext ctx ∧ checkTree ctx appeal = true :=
  Proofs.proofpIff

theorem accepts_iff {ctx : Context} {appeal : Appeal} {claim : Formula} :
    level.Accepts ctx appeal claim ↔
      SourceContext ctx ∧ checkTree ctx appeal = true ∧ appeal.claim = claim :=
  Proofs.acceptsIff

theorem check_tree_derives {ctx : Context} (ready : SourceContext ctx) {appeal : Appeal}
    (accepted : checkTree ctx appeal = true) : Level1.Derives ctx appeal.claim :=
  Proofs.checkTreeDerives ready appeal accepted

theorem check_forest_derives {ctx : Context} (ready : SourceContext ctx)
    {appeals : List Appeal} (accepted : checkForest ctx appeals = true) :
    ∀ f ∈ appeals.map Appeal.claim, Level1.Derives ctx f :=
  Proofs.checkForestDerives ready appeals accepted

theorem level_contract : level.Contract :=
  Proofs.levelContract

theorem checked_witness {ctx : Context} {appeal : Appeal} {f : Formula}
    (accepted : level.Accepts ctx appeal f) : ∃ witness, Level1.level.Accepts ctx witness f :=
  Level1.derives_witness (level_contract accepted)

theorem check_sound {ctx : Context} {appeal : Appeal} {f : Formula} {interpret : Interpretation}
    (accepted : level.Accepts ctx appeal f) (compatible : Level1.Compatible interpret)
    (satisfies : ctx.Satisfies interpret) : f.Valid interpret :=
  level_contract.sound accepted compatible satisfies

end Silmaril.Milawa.Level6
