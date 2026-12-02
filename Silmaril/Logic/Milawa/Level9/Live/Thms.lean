module

public import Silmaril.Logic.Milawa.Level9.Live.Defs
public import Silmaril.Logic.Milawa.ClauseRewrite.Ordered.Thms
public import Silmaril.Logic.Milawa.Level8.Wrapper.Defs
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

theorem Computation.claimsGuard_iff (computed : Computation) (ctx : Context)
    (original result : List Term) (goal : Formula) (claims : List Formula) :
    computed.claimsGuard ctx original result goal claims = true ↔
      Level8.clause original = some goal ∧ computed.traces.map (·.header.lhs) = original ∧
      computed.traces.map (·.header.rhs) = result ∧
      (∃ forward, Level8.clause result = some forward ∧ claims = [forward]) ∧
      computed.traces.all (Forward.traceOk ctx) = true :=
  Proofs.computationGuardIff computed ctx original result goal claims

/-- The forward builder consumes the actual checked residual appeal. -/
theorem Computation.build_checked {ctx : Context} {original result : List Term} {goal claim : Formula}
    {computed : Computation} {child : Appeal}
    (guard : computed.claimsGuard ctx original result goal [claim] = true)
    (ready : Level8.Wrapper.SourceContext ctx) (childOK : Level1.level.Accepts ctx child claim) :
    ∃ witness, computed.build ctx result child = some witness ∧ Level1.level.Accepts ctx witness goal :=
  Proofs.build_checked guard ready childOK

theorem build_from_claims {ctx : Context} {worlds : List World} {index : Nat} {theory : String}
    {original result : List Term} {goal : Formula} {claims : List Formula} {computed : Computation}
    (success : compute ctx worlds index theory original = some computed)
    (guard : claimsGuard ctx worlds index theory original result goal claims = true)
    (ready : Level8.Wrapper.SourceContext ctx)
    (proved : ∀ f ∈ claims, Level1.Derives ctx f) :
    ∃ (child witness : Appeal), [child.claim] = claims ∧
      computed.build ctx result child = some witness ∧ Level1.level.Accepts ctx witness goal :=
  Proofs.build_from_claims success guard ready proved

end Silmaril.Milawa.Level9.Live
