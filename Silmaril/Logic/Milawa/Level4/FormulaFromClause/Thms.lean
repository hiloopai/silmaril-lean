module

public import Silmaril.Logic.Milawa.Level4.FormulaFromClause.Defs
import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Proofs.Logic.Milawa.Level4.FormulaFromClause

public section

namespace Silmaril.Milawa.Level4.FormulaFromClause

theorem sourceOk_iff (method : String) (claim : Formula) (premises : List Formula)
    (extrasNil : Bool) :
    sourceOk method claim premises extrasNil = true ↔ SourceGuard method claim premises extrasNil :=
  Proofs.sourceOk_iff method claim premises extrasNil

theorem derives {ctx : Context} {method : String} {claim : Formula}
    {premises : List Formula} {extrasNil : Bool} (facts : Wrapper.Facts ctx)
    (accepted : sourceOk method claim premises extrasNil = true)
    (children : ∀ f ∈ premises, Level1.Derives ctx f) : Level1.Derives ctx claim :=
  Proofs.derives facts accepted children

theorem witness {ctx : Context} {method : String} {claim : Formula}
    {premises : List Formula} {extrasNil : Bool} (facts : Wrapper.Facts ctx)
    (accepted : sourceOk method claim premises extrasNil = true)
    (children : ∀ f ∈ premises, Level1.Derives ctx f) :
    ∃ appeal, Level1.level.Accepts ctx appeal claim :=
  Level1.derives_witness (derives facts accepted children)

end Silmaril.Milawa.Level4.FormulaFromClause
