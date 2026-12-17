module

public import Silmaril.SSA.SameToken.Reach.Defs
import Silmaril.Proofs.SSA.SameToken.Reach

/-! **Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/total-runs.md` §4 (O1)(c),
revision `95e9c8ce9ffb4a0ef2b90529e09df2e79f50fad2`.
Independent Silmaril proofs at a common obligation token. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Pool.SameToken.Example

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg TotalBounds
open scoped Pointwise ProdAlg

noncomputable section

variable {ℓ a t : ℕ}

/-- Neither address is hard-coded in the initializing tree. -/
theorem allocateProbe_supported (i : ℕ) : Supports (∅ : Set ℕ) (allocateProbe i) :=
  Proofs.allocateProbe_supported i

/-- Two actual solo steps from the empty closed SC pool reach the
physical input. Pool states carry no logical ceiling. -/
theorem reachable (i : ℕ) (fa : a ≠ t) (fl : ℓ ≠ t) (sep : ℓ ≠ a) :
    let E := Env.still ((model ℕ).lab K) (SSA.Std.statePart (emp : Heap ℕ))
    let first := Cfg.closed t (allocateProbe i) (SSA.Std.statePart (emp : Heap ℕ))
    let last := Cfg.one (table ℓ a i) t (probe ℓ a) (input ℓ a (.obs 0 ∅) (.num i)).1 none
    Start E {t} Tbl.nil t (SSA.Std.statePart emp) none PUnit.unit ∧ Fits T.sem first (E.part PUnit.unit) ∧
      (sys (model ℕ).Mt T.sem E).SReach ({t}, first, PUnit.unit) ({ℓ, a, t}, last, PUnit.unit) ∧
      Fits T.sem last (E.part PUnit.unit) :=
  Proofs.reachable i fa fl sep

end
end SSA.Pool.SameToken.Example
