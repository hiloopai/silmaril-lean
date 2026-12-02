module

public import Silmaril.Logic.Milawa.Level5.Defs
import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Proofs.Logic.Milawa.Level5.ClauseUpdate
import Silmaril.Proofs.Logic.Milawa.Level5.Context
import Silmaril.Proofs.Logic.Milawa.Level5.EqualityTrace
import Silmaril.Proofs.Logic.Milawa.Level5.Fixed
import Silmaril.Proofs.Logic.Milawa.Level5.Lambda

public section

namespace Silmaril.Milawa.Level5.Proofs

universe u

variable {Lower : Type u} {ctx : Context}

theorem local_derives {claim : Formula} {premises : List Formula} {r : Rule} {extras : Extras Lower}
    (ready : SourceContext ctx) (checked : localOk ctx claim premises r extras = true)
    (children : ∀ f ∈ premises, Level1.Derives ctx f) : Level1.Derives ctx claim := by
  cases r <;> cases extras <;> simp only [localOk] at checked <;> try contradiction
  · exact EqualityTrace.Proofs.derives ready checked
  · exact ClauseUpdate.Proofs.derives ready checked children
  · exact Lambda.Proofs.derives ready checked children
  · exact Fixed.Proofs.splitDerives ready checked children
  · exact Fixed.Proofs.conditionalDerives ready checked children

theorem step_derives {lower : LowerStep Lower} {method : Level1.Method} {claim : Formula}
    {premises : List Formula} {extras : Extras Lower} (sound : lower.Sound)
    (ready : SourceContext ctx) (checked : step lower ctx method claim premises extras = true)
    (children : ∀ f ∈ premises, Level1.Derives ctx f) : Level1.Derives ctx claim := by
  have branch := (Bool.and_eq_true_iff.mp checked).2
  cases h : ruleOfMethod method with
  | some r => exact local_derives ready (by simpa only [h] using branch) children
  | none =>
    cases extras <;> simp only [h] at branch <;> try contradiction
    · exact sound ready branch children
    · exact sound ready branch children

mutual
  private theorem treeDerives {lower : LowerStep Lower} (sound : lower.Sound)
      (ready : SourceContext ctx) (a : Appeal Lower)
      (checked : a.checkTree lower ctx = true) : Level1.Derives ctx a.claim := by
    cases a with
    | node method f children extras =>
      have ⟨localCheck, forestCheck⟩ := Bool.and_eq_true_iff.mp checked
      exact step_derives sound ready localCheck (forestDerives sound ready children forestCheck)

  private theorem forestDerives {lower : LowerStep Lower} (sound : lower.Sound)
      (ready : SourceContext ctx) (as : List (Appeal Lower))
      (checked : Appeal.checkForest lower ctx as = true) :
      ∀ f ∈ as.map Appeal.claim, Level1.Derives ctx f := by
    cases as with
    | nil => simp
    | cons first rest =>
      have ⟨firstOk, restOk⟩ := Bool.and_eq_true_iff.mp checked
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact treeDerives sound ready first firstOk
      · exact forestDerives sound ready rest restOk f hf
end

theorem level_contract {lower : LowerStep Lower} (sound : lower.Sound) :
    (level lower).Contract := by
  intro c a f accepted
  simp only [Level.Accepts, level] at accepted
  split at accepted
  · rename_i checked
    obtain ⟨ctxOk, treeOk⟩ := Bool.and_eq_true_iff.mp checked
    obtain rfl := Option.some.inj accepted
    exact treeDerives sound (admitted ctxOk) a treeOk
  · cases accepted

end Silmaril.Milawa.Level5.Proofs
