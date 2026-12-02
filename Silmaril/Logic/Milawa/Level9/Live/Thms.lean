module

public import Silmaril.Logic.Milawa.Level9.Live.Defs
public import Silmaril.Logic.Milawa.ClauseRewrite.Ordered.Thms
import Silmaril.Proofs.Logic.Milawa.Level9.Live

public section

namespace Silmaril.Milawa.Level9.Live

open Level1 (Appeal)
open ClauseRewrite.Live (Control urewrite)

theorem compute_spec {ctx : Context} {worlds : List World} {index : Nat} {theory : String}
    {original : List Term} {computed : Computation}
    (success : compute ctx worlds index theory original = some computed) :
    ∃ world, World.resolve ctx index worlds = some world ∧ World.valid ctx world = true ∧
      original.mapM (fun term => urewrite (Control.fromWorld ctx world theory) world.urwn term true) =
        some computed.traces :=
  Proofs.compute_spec success

theorem build_from_claims {ctx : Context} {worlds : List World} {index : Nat} {theory : String}
    {original result : List Term} {goal : Formula} {claims : List Formula} {computed : Computation}
    (success : compute ctx worlds index theory original = some computed)
    (guard : claimsGuard ctx worlds index theory original result goal claims = true)
    (arity : Level8.TraceArities ctx) (facts : computed.steps.rewriteFacts ctx)
    (proved : ∀ f ∈ claims, Level1.Derives ctx f) :
    ∃ (child witness : Appeal), [child.claim] = claims ∧
      computed.build ctx result child = some witness ∧ Level1.level.Accepts ctx witness goal :=
  Proofs.build_from_claims success guard arity facts proved

end Silmaril.Milawa.Level9.Live
