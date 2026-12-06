module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Producer.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Taint.Defs
import Silmaril.Proofs.Compiler.Core.GlobalBranch.StoreChainTaint

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Producer

open CoreAdapter

/-- A checked literal-store prefix leaves the taint environment unchanged
and emits no control candidates. The suffix runs in exactly the original
environment at the remaining fuel. No claim about address candidates is
needed for this conclusion. -/
theorem taint_fold {p loc marker ci source raw budget rows}
    (c : Spine p loc marker ci source raw budget rows) (s : Taint.Scope)
    (expand : Path → Path → TypedProfile.Pure → Option TypedProfile.Pure)
    (n : Nat) (p₀ : Path) (e : Taint.Env) (o : Taint.Output)
    (h : Taint.walkWith s expand (n+c.stores.length) p₀ e source = some o) :
    ∃ tail, Taint.walkWith s expand n (p₀ ++ c.readerPath) e c.reader.source = some tail ∧
      o.env = tail.env ∧ o.atoms = tail.atoms ∧ o.deps.ctrl = tail.deps.ctrl :=
  taintFoldProof c s expand n p₀ e o h

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Producer
