module

public import Silmaril.Logic.Milawa.Level4.CCStepLemmas.Defs
import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Proofs.Logic.Milawa.Level4.CCStepLemmas

public section

namespace Silmaril.Milawa.Level4.CCStepLemmas

theorem sourceOk_iff (method : String) (claim : Formula) (premises : List Formula)
    (extrasNil : Bool) :
    sourceOk method claim premises extrasNil = true ↔ SourceGuard method claim premises extrasNil :=
  Proofs.sourceOk_iff method claim premises extrasNil

theorem derives {ctx : Context} {method : String} {claim : Formula}
    {premises : List Formula} {extrasNil : Bool} (facts : Wrapper.Facts ctx)
    (checked : sourceOk method claim premises extrasNil = true)
    (children : ∀ f ∈ premises, Level1.Derives ctx f) : Level1.Derives ctx claim :=
  Proofs.derives facts checked children

theorem witness {ctx : Context} {method : String} {claim : Formula}
    {premises : List Formula} {extrasNil : Bool} (facts : Wrapper.Facts ctx)
    (checked : sourceOk method claim premises extrasNil = true)
    (children : ∀ f ∈ premises, Level1.Derives ctx f) :
    ∃ appeal, Level1.level.Accepts ctx appeal claim :=
  Level1.derives_witness (derives facts checked children)

end Silmaril.Milawa.Level4.CCStepLemmas
