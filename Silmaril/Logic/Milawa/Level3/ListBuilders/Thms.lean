module

public import Silmaril.Logic.Milawa.Level3.ListBuilders.Defs
import Silmaril.Proofs.Logic.Milawa.Level3.ListBuilders.Guards
import Silmaril.Proofs.Logic.Milawa.Level3.ListBuilders.Derivation

public section

namespace Silmaril.Milawa.Level3.ListBuilders

/-- The checker agrees with the four pinned local guards on the typed appeal view. -/
theorem sourceOk_iff (ctx : Context) (method : Level1.Method) (claim : Formula)
    (premises : List Formula) (extras : Extras) :
    sourceOk ctx method claim premises extras = true ↔ SourceGuard ctx method claim premises extras :=
  Proofs.sourceOk_iff ctx method claim premises extras

/-- The four builders preserve Level 1 derivability in the same context.
The local guards and the immediate child derivations suffice. -/
theorem derives {ctx : Context} {method : Level1.Method} {claim : Formula}
    {premises : List Formula} {extras : Extras}
    (accepted : sourceOk ctx method claim premises extras = true)
    (children : ∀ f ∈ premises, Level1.Derives ctx f) : Level1.Derives ctx claim :=
  Proofs.derives accepted children

end Silmaril.Milawa.Level3.ListBuilders
