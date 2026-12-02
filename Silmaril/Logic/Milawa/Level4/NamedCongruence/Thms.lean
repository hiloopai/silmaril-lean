module

public import Silmaril.Logic.Milawa.Level4.NamedCongruence.Defs
import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Proofs.Logic.Milawa.Level4.NamedCongruence

public section

namespace Silmaril.Milawa.Level4.NamedCongruence

theorem sourceOk_iff (ctx : Context) (method : String) (claim : Formula) (premises : List Formula)
    (extrasNil : Bool) :
    sourceOk ctx method claim premises extrasNil = true ↔ SourceGuard ctx method claim premises extrasNil :=
  Proofs.sourceOk_iff ctx method claim premises extrasNil

theorem derives {ctx : Context} {method : String} {claim : Formula}
    {premises : List Formula} {extrasNil : Bool} (facts : Wrapper.Facts ctx)
    (accepted : sourceOk ctx method claim premises extrasNil = true)
    (children : ∀ f ∈ premises, Level1.Derives ctx f) : Level1.Derives ctx claim :=
  Proofs.derives facts accepted children

theorem witness {ctx : Context} {method : String} {claim : Formula}
    {premises : List Formula} {extrasNil : Bool} (facts : Wrapper.Facts ctx)
    (accepted : sourceOk ctx method claim premises extrasNil = true)
    (children : ∀ f ∈ premises, Level1.Derives ctx f) :
    ∃ appeal, Level1.level.Accepts ctx appeal claim :=
  Level1.derives_witness (derives facts accepted children)

end Silmaril.Milawa.Level4.NamedCongruence
