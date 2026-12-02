module

public import Silmaril.Logic.Milawa.Level6.Defs
import Silmaril.Proofs.Logic.Milawa.Level6.Split
import Silmaril.Proofs.Logic.Milawa.Level6.Checker
import Silmaril.Logic.Milawa.Level1.Thms

public section

namespace Silmaril.Milawa.Level6

open ClauseRules Builders

universe u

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

theorem step_derives {Prior : Type u} {prior : PriorStep Prior} (inherited : prior.Sound)
    {ctx : Context} (ready : SourceContext ctx) {method : Level1.Method}
    {claim : Formula} {children : List Formula} {extras : Extras Prior}
    (accepted : step prior ctx method claim children extras = true)
    (proofs : ∀ f ∈ children, Level1.Derives ctx f) : Level1.Derives ctx claim :=
  Proofs.stepDerives inherited ready accepted proofs

theorem level_contract {Prior : Type u} {prior : PriorStep Prior} (inherited : prior.Sound) :
    (level prior).Contract :=
  Proofs.levelContract inherited

theorem checked_witness {Prior : Type u} {prior : PriorStep Prior} (inherited : prior.Sound)
    {ctx : Context} {appeal : Appeal Prior} {f : Formula}
    (accepted : (level prior).Accepts ctx appeal f) :
    ∃ witness, Level1.level.Accepts ctx witness f :=
  Level1.derives_witness (level_contract inherited accepted)

end Silmaril.Milawa.Level6
