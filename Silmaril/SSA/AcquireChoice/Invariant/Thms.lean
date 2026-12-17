module

public import Silmaril.SSA.AcquireChoice.Invariant.Defs
public import Silmaril.SSA.Krishnaswami.Std.Thr.Thms
public import Silmaril.SSA.Krishnaswami.Thread.Held.Thms
import Silmaril.Proofs.SSA.AcquireChoice.Invariant

/-!
# The two payloads, precision and equivariance

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/total-runs.md` §10.2 X5(c)–(d),
revision `aa55df56b101537cecd84b3411535fad12ca07fb`. Independent Silmaril proof.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/acquire-choice.md`.
-/

public section

namespace SSA.Pool.AcquireChoice

open Nom SepAlg
open scoped Pointwise ProdAlg

noncomputable section

/-- The two and only two payloads of the outer invariant. -/
theorem mem_gate (p : Resource) (i : ℕ) :
    p ∈ sem (gate i) ↔ p = parcel i false ∨ p = parcel i true := by
  change (∃ b : Bool, p = parcel i b) ↔ _
  simp only [Bool.exists_bool]

/-- The half and the whole have incompatible annotations. -/
theorem parcel_ne (i : ℕ) : parcel i false ≠ parcel i true :=
  Proofs.parcel_ne i

/-- Any two instances below the same whole must agree, including at the mixed formula. -/
theorem precise (φ : Formula) : Precise sem φ :=
  Proofs.precise φ

/-- Satisfying resources have no held locks. -/
theorem noHeld (φ : Formula) (r : Resource) (hr : r ∈ sem φ) : NoHeld r :=
  Proofs.noHeld φ r hr

/-- Finite permutations carry satisfying resources to satisfying resources. -/
theorem equivariant (π : FinPerm ℕ) (φ : Formula) (r : Resource) (hr : r ∈ sem φ) :
    π • r ∈ sem (π • φ) :=
  Proofs.equivariant π φ r hr

/-- Either delivery makes exactly the inner name known. -/
theorem supp_parcel (i : ℕ) (b : Bool) : supp (𝔸 := ℕ) (parcel i b) = {i} :=
  Proofs.supp_parcel i b

/-! ## Limit of the standard formula language -/

variable {A : Type} [DecidableEq A] [Infinite A]

/-- Even if heap contents vary, a fixed closed standard formula fixes all non-heap tokens. -/
theorem standard_fixed_tokens (φ : Std.Fml A) {p q : Part A (Heap A) (Std.Fml A)}
    (hp : p ∈ φ.sem) (hq : q ∈ φ.sem) : p.2 = q.2 :=
  Proofs.standard_fixed_tokens φ hp hq

/-- No formula in the standard language permits the two kinds of payload used here,
whatever annotations are chosen for the inner lock. -/
theorem standard_not_mixed (φ L H : Std.Fml A) (i : A) :
    ¬ (cell (Heap A) i (halfCell false L) ∈ φ.sem ∧
      cell (Heap A) i (LCell.full false H) ∈ φ.sem) :=
  Proofs.standard_not_mixed φ L H i

end
end SSA.Pool.AcquireChoice
