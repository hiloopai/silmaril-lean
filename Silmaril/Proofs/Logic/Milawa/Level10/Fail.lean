module

public import Silmaril.Logic.Milawa.Level10.Fail.Defs
import Silmaril.Logic.Milawa.Level1.Thms

public section

namespace Silmaril.Milawa.Level10.Fail.Proofs

theorem claimsGuardIff (ctx : Context) (worlds : List World) (index : Nat) (plan : Plan)
    (goal : Formula) (claims : List Formula) :
    claimsGuard ctx worlds index plan goal claims = true ↔
      (World.find index worlds).isSome = true ∧
      plan.clause.all (Level8.termAtbl ctx) = true ∧
      Level8.clause plan.clause = some goal ∧ claims = [goal] := by
  simp [claimsGuard, and_assoc]

theorem buildFromClaims {ctx : Context} {worlds : List World} {index : Nat} {plan : Plan}
    {goal : Formula} {claims : List Formula}
    (guard : claimsGuard ctx worlds index plan goal claims = true)
    (proved : ∀ f ∈ claims, Level1.Derives ctx f) :
    ∃ child, [child.claim] = claims ∧
      build ctx worlds index plan goal [child] = some child ∧ Level1.level.Accepts ctx child goal := by
  have order := ((claimsGuardIff ctx worlds index plan goal claims).1 guard).2.2.2
  obtain ⟨child, accepted⟩ := Level1.derives_witness (proved goal (by simp [order]))
  have childOrder : [child.claim] = claims := by rw [(Level1.accepts_iff.1 accepted).2, order]
  exact ⟨child, childOrder, by simp [build, childOrder, guard], accepted⟩

end Silmaril.Milawa.Level10.Fail.Proofs
