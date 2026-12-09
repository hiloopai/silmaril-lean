module

public import Silmaril.Logic.Milawa.Level10.Fail.Defs
import Silmaril.Proofs.Logic.Milawa.Level10.Fail

public section

namespace Silmaril.Milawa.Level10.Fail

/-- The exact local source checks on the decoded FAIL payload and ordered
child conclusions. `Level8.clause` supplies the nonempty-clause test. -/
theorem claimsGuard_iff (ctx : Context) (worlds : List World) (index : Nat) (plan : Plan)
    (goal : Formula) (claims : List Formula) :
    claimsGuard ctx worlds index plan goal claims = true ↔
      (World.find index worlds).isSome = true ∧
      plan.clause.all (Level8.termAtbl ctx) = true ∧
      Level8.clause plan.clause = some goal ∧ claims = [goal] :=
  Proofs.claimsGuardIff ctx worlds index plan goal claims

theorem derives_of_guard {ctx : Context} {worlds : List World} {index : Nat} {plan : Plan}
    {goal : Formula} {claims : List Formula}
    (guard : claimsGuard ctx worlds index plan goal claims = true)
    (proved : ∀ f ∈ claims, Level1.Derives ctx f) : Level1.Derives ctx goal :=
  proved goal (((claimsGuard_iff ctx worlds index plan goal claims).mp guard).2.2.2 ▸ by simp)

/-- The builder returns the child witness itself in the caller's context. -/
theorem build_from_claims {ctx : Context} {worlds : List World} {index : Nat} {plan : Plan}
    {goal : Formula} {claims : List Formula}
    (guard : claimsGuard ctx worlds index plan goal claims = true)
    (proved : ∀ f ∈ claims, Level1.Derives ctx f) :
    ∃ child, [child.claim] = claims ∧
      build ctx worlds index plan goal [child] = some child ∧ Level1.level.Accepts ctx child goal :=
  Proofs.buildFromClaims guard proved

end Silmaril.Milawa.Level10.Fail
