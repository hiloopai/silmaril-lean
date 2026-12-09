module

public import Silmaril.Logic.Milawa.Level5.Defs
import Silmaril.Logic.Milawa.Level4.Thms
import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Proofs.Logic.Milawa.Level5.ClauseUpdate
import Silmaril.Proofs.Logic.Milawa.Level5.Context
import Silmaril.Proofs.Logic.Milawa.Level5.EqualityTrace
import Silmaril.Proofs.Logic.Milawa.Level5.Fixed
import Silmaril.Proofs.Logic.Milawa.Level5.Lambda
import Silmaril.Proofs.Logic.Milawa.Level5.Wrapper

public section

namespace Silmaril.Milawa.Level5.Proofs

variable {ctx : Context}

theorem local_derives {claim : Formula} {premises : List Formula} {r : Rule} {extras : Extras}
    (ready : SourceContext ctx) (checked : localOk ctx claim premises r extras = true)
    (children : ∀ f ∈ premises, Level1.Derives ctx f) : Level1.Derives ctx claim := by
  cases r <;> cases extras <;> simp only [localOk] at checked <;> try contradiction
  · exact EqualityTrace.Proofs.derives ready checked
  · exact ClauseUpdate.Proofs.derives ready checked children
  · exact Lambda.Proofs.derives ready checked children
  · exact Fixed.Proofs.splitDerives ready checked children
  · exact Fixed.Proofs.conditionalDerives ready checked children

theorem step_derives {method : Level1.Method} {claim : Formula}
    {premises : List Formula} {extras : Extras}
    (ready : SourceContext ctx) (checked : step ctx method claim premises extras = true)
    (children : ∀ f ∈ premises, Level1.Derives ctx f) : Level1.Derives ctx claim := by
  cases h : ruleOfMethod method with
  | some r =>
    simp only [step, h, Bool.and_eq_true] at checked
    exact local_derives ready checked.2 children
  | none =>
    cases extras <;> simp only [step, h] at checked <;> try contradiction
    · exact Level4.step_derives (toLevel4 ready) checked children
    · exact Level4.step_derives (toLevel4 ready) checked children

mutual
  private theorem treeDerives (ready : SourceContext ctx) (a : Appeal)
      (checked : a.checkTree ctx = true) : Level1.Derives ctx a.claim := by
    cases a with
    | node method f children extras =>
      have ⟨localCheck, forestCheck⟩ := Bool.and_eq_true_iff.mp checked
      exact step_derives ready localCheck (forestDerives ready children forestCheck)

  private theorem forestDerives (ready : SourceContext ctx) (as : List Appeal)
      (checked : Appeal.checkForest ctx as = true) :
      ∀ f ∈ as.map Appeal.claim, Level1.Derives ctx f := by
    cases as with
    | nil => simp
    | cons first rest =>
      have ⟨firstOk, restOk⟩ := Bool.and_eq_true_iff.mp checked
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact treeDerives ready first firstOk
      · exact forestDerives ready rest restOk f hf
end

theorem level_contract : level.Contract := by
  intro c a f accepted
  simp only [Level.Accepts, level] at accepted
  split at accepted
  · rename_i checked
    obtain ⟨ctxOk, treeOk⟩ := Bool.and_eq_true_iff.mp checked
    obtain rfl := Option.some.inj accepted
    exact treeDerives (admitted ctxOk) a treeOk
  · cases accepted

end Silmaril.Milawa.Level5.Proofs
