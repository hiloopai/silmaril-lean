module

public import Silmaril.Logic.Milawa.Level3.Context.Defs
import Silmaril.Proofs.Logic.Milawa.Level3.Context

public section

namespace Silmaril.Milawa.Level3

theorem checkContext_iff (ctx : Context) :
    checkContext ctx = true ↔ SourceContext ctx :=
  Proofs.checkContext_iff ctx

end Silmaril.Milawa.Level3
