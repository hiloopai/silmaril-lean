module

public import Silmaril.SSA.SameToken.Read.Defs
import Silmaril.Proofs.SSA.SameToken.Read

/-! **Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/total-runs.md` §4 (O1)(c),
revision `95e9c8ce9ffb4a0ef2b90529e09df2e79f50fad2`.
Independent Silmaril proofs at a common obligation token. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Pool.SameToken.Example

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg TotalBounds
open scoped Pointwise ProdAlg

noncomputable section

variable {ℓ a : ℕ} {o : Obs} {i : ℕ} {D : Finset ℕ}

/-- Denotation of the same open region at every input. -/
theorem region_den (ℓ a : ℕ) : region.den (((), a), ℓ) = probe ℓ a :=
  Proofs.region_den ℓ a

/-- The standard probe and the known return agree in all five
observations, including deadlock, on the whole lock. -/
theorem probe_eq (hl : ℓ ∈ D) (ha : a ∈ D) :
    EquivRet (model ℕ).Mt T.sem D (probe ℓ a) (Tree.ret (.num i)) (input ℓ a o (.num i)).1 :=
  Proofs.probe_eq hl ha

/-- With a positive ceiling and no levels held, the probe has the
threadwise total triple directly. -/
theorem probe_total {m : WithTop ℕ} (pos : 0 < m) (hl : ℓ ∈ D) (ha : a ∈ D) :
    SafePT (post ℓ a (.obs m ∅)) D (probe ℓ a) (input ℓ a (.obs m ∅) (.num i)) m ∅ :=
  Proofs.probe_total pos hl ha

end
end SSA.Pool.SameToken.Example
