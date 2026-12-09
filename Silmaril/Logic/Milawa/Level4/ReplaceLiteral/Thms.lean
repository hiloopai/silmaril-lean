module

public import Silmaril.Logic.Milawa.Level4.ReplaceLiteral.Defs
import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Logic.Milawa.Level4.Wrapper.Thms
import Silmaril.Proofs.Logic.Milawa.Level4.ReplaceLiteral

public section

namespace Silmaril.Milawa.Level4.ReplaceLiteral

theorem sourceOk_iff (method : String) (claim : Formula) (premises : List Formula)
    (extrasNil : Bool) :
    sourceOk method claim premises extrasNil = true ↔ SourceGuard method claim premises extrasNil :=
  Proofs.sourceOk_iff method claim premises extrasNil

theorem derives {ctx : Context} {method : String} {claim : Formula}
    {premises : List Formula} {extrasNil : Bool}
    (wrapper : Wrapper.check ctx = true) (localOk : sourceOk method claim premises extrasNil = true)
    (children : ∀ child ∈ premises, Level1.Derives ctx child) : Level1.Derives ctx claim :=
  Proofs.derives ((Wrapper.check_iff ctx).mp wrapper) localOk children

theorem witness {ctx : Context} {method : String} {claim : Formula}
    {premises : List Formula} {extrasNil : Bool}
    (wrapper : Wrapper.check ctx = true) (localOk : sourceOk method claim premises extrasNil = true)
    (children : ∀ child ∈ premises, Level1.Derives ctx child) :
    ∃ appeal, Level1.level.Accepts ctx appeal claim :=
  Level1.derives_witness (derives wrapper localOk children)

end Silmaril.Milawa.Level4.ReplaceLiteral
