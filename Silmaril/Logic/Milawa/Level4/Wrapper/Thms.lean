module

public import Silmaril.Logic.Milawa.Level4.Wrapper.Defs
public import Silmaril.Logic.Milawa.Level3.Context.Defs
import Silmaril.Proofs.Logic.Milawa.Level4.Wrapper

public section

namespace Silmaril.Milawa.Level4.Wrapper

theorem check_iff (ctx : Context) : check ctx = true ↔ Facts ctx :=
  Proofs.check_iff ctx

theorem Facts.caseSplit {ctx : Context} (facts : Facts ctx) : CaseSplit.Obligations ctx :=
  ⟨facts.ifArity, facts.theorems _ (by simp [requiredTheorems, addedTheorems])⟩

end Silmaril.Milawa.Level4.Wrapper

namespace Silmaril.Milawa.Level4

theorem checkContext_iff (ctx : Context) : checkContext ctx = true ↔ SourceContext ctx :=
  Wrapper.check_iff ctx

theorem SourceContext.toLevel3 {ctx : Context} (ready : SourceContext ctx) :
    Level3.SourceContext ctx :=
  Wrapper.Proofs.toLevel3 ready

end Silmaril.Milawa.Level4
