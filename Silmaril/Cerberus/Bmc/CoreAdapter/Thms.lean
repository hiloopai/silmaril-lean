module

public import Silmaril.Cerberus.Bmc.CoreAdapter.Defs
import Silmaril.Proofs.Cerberus.Bmc.CoreAdapter.Correctness

@[expose] public section

namespace Silmaril.Cerberus.Bmc.CoreAdapter

open CorePreexec Preexec

variable {M : MemoryModel} {a bty sym σ : Type}

/-- No accepted shape can drop its continuation, at any valuation. -/
theorem dropCont_false (b : Body σ) (v : σ) : dropCont b v = false :=
  Proofs.Cerberus.Bmc.CoreAdapter.dropCont_false b v

/-- The checked syntax conversion satisfies the independent lowering rules. -/
theorem lower_sound (f : Facts M a bty sym σ) (p : Path) (e : Core.Expr M a bty sym)
    (b : Body σ) (h : lower f p e = .ok b) : Lowers f p e b :=
  Proofs.Cerberus.Bmc.CoreAdapter.lower_sound f p e b h

/-- The returned pre-execution comes from the rule-derived body and the checked
Preexec generator, including its duplicate-ID rejection. -/
theorem lowerPreexec_sound (f : Facts M a bty sym σ) (e : Core.Expr M a bty sym)
    (deps : DependencyCandidates) (p : Preexecution σ) (h : lowerPreexec f e deps = .ok p) :
    ∃ b, Lowers f [] e b ∧ generate b deps = some p :=
  Proofs.Cerberus.Bmc.CoreAdapter.lowerPreexec_sound f e deps p h

end Silmaril.Cerberus.Bmc.CoreAdapter
