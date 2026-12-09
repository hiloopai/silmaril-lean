module

public import Silmaril.Logic.Milawa.Level4.SplitExtensions.Defs
import Silmaril.Proofs.Logic.Milawa.Level4.SplitExtensions

public section

namespace Silmaril.Milawa.Level4.SplitExtensions

theorem sourceOk_iff (rule : Rule) (claim : Formula) (premises : List Formula)
    (extrasNil : Bool) :
    sourceOk rule claim premises extrasNil = true ↔ SourceGuard rule claim premises extrasNil :=
  Proofs.sourceOk_iff rule claim premises extrasNil

theorem derives {ctx : Context} {rule : Rule} {claim : Formula}
    {premises : List Formula} {extrasNil : Bool} (ready : SourceContext ctx)
    (accepted : sourceOk rule claim premises extrasNil = true)
    (children : ∀ child ∈ premises, Level1.Derives ctx child) : Level1.Derives ctx claim :=
  Proofs.derives ready accepted children

end Silmaril.Milawa.Level4.SplitExtensions
