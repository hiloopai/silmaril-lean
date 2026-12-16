module

public import Silmaril.SSA.ConcurrentAudit.Witness.Defs
import Silmaril.Proofs.SSA.ConcurrentAudit.Witness

/-! New tests of the existential rule in Neel Krishnaswami's *ssa-v2*,
concurrent model §5.12. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.ConcurrentAudit.Witness

open Ref
open scoped ProdAlg

variable (A : Type) [DecidableEq A] [Infinite A]

/-- Even with only the environment known, the premise of the existential
rule holds for the weakened term and exit. -/
theorem visible : envOnly A (exit A).wk (term A).wk (pre A) := Proofs.visible A

/-- After hiding the witness, the same test can offer the name of an
owned heap cell as a fresh lock. The exit assertion then fails. -/
theorem hidden : ¬ envOnly A (exit A) (term A) (pre A).ex := Proofs.hidden A

/-- The pinned judgment requires knowledge of the part. The original
existential rule therefore proves the conclusion. -/
theorem restored : CValidReg (exit A) (term A) (pre A).ex :=
  CValidReg.ex Std.equivariant Heap.w1 (fun γ q mem D hγ _ => visible A γ q mem D hγ)

end SSA.ConcurrentAudit.Witness
