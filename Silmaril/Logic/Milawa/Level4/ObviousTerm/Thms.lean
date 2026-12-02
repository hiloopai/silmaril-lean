module

public import Silmaril.Logic.Milawa.Level4.ObviousTerm.Defs
import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Proofs.Logic.Milawa.Level4.ObviousTerm

public section

namespace Silmaril.Milawa.Level4.ObviousTerm

theorem obvious_iff (t : Term) : obvious t = true ↔ Obvious t :=
  Proofs.obvious_iff t

theorem sourceOk_iff (ctx : Context) (method : String) (claim : Formula)
    (premises : List Formula) (extrasNil : Bool) :
    sourceOk ctx method claim premises extrasNil = true ↔ SourceGuard ctx method claim premises extrasNil :=
  Proofs.sourceOk_iff ctx method claim premises extrasNil

theorem derives {ctx : Context} {method : String} {claim : Formula}
    {premises : List Formula} {extrasNil : Bool} (facts : Wrapper.Facts ctx)
    (checked : sourceOk ctx method claim premises extrasNil = true) : Level1.Derives ctx claim :=
  Proofs.derives facts checked

theorem witness {ctx : Context} {method : String} {claim : Formula}
    {premises : List Formula} {extrasNil : Bool} (facts : Wrapper.Facts ctx)
    (checked : sourceOk ctx method claim premises extrasNil = true) :
    ∃ appeal, Level1.level.Accepts ctx appeal claim :=
  Level1.derives_witness (derives facts checked)

end Silmaril.Milawa.Level4.ObviousTerm
