module

public import Silmaril.Logic.Milawa.Level4.RewriteTrace.Defs
import Silmaril.Proofs.Logic.Milawa.Level4.RewriteTrace

public section

namespace Silmaril.Milawa.Level4.RewriteTrace

theorem sourceOk_iff (ctx : Context) (mode : Mode) (claim : Formula) (premises : List Formula)
    (extras : Option Extras) :
    sourceOk ctx mode claim premises extras = true ↔ SourceGuard ctx mode claim premises extras :=
  Proofs.sourceOk_iff ctx mode claim premises extras

theorem derives {ctx : Context} {mode : Mode} {claim : Formula} {premises : List Formula}
    {extras : Option Extras} (ready : SourceContext ctx)
    (accepted : sourceOk ctx mode claim premises extras = true)
    (children : ∀ f ∈ premises, Level1.Derives ctx f) : Level1.Derives ctx claim :=
  Proofs.derives ready accepted children

end Silmaril.Milawa.Level4.RewriteTrace
