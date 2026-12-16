module

public import Silmaril.SSA.MixedSCBounds.Strong.Thms
public import Silmaril.SSA.CASOutcomes.Thms

/-! The local condition for projection to strong SC. It allows
duplicate values and older messages equal to the CAS expectation. -/

@[expose] public section
namespace Silmaril.SSA.MixedSCBounds
open _root_.SSA SSA.Nom SSA.RAV

variable {𝔸 : Type}

/-- Every readable mismatch has the current value. -/
def LastMismatch (h : Hist 𝔸) (floor : ℕ) (expected : Val 𝔸) : Prop :=
  ∀ t e, h.Reads floor t e → e.1 ≠ expected → e.1 = h.lastVal

variable [DecidableEq 𝔸] [Infinite 𝔸]

/-- Only CAS requires an extra hypothesis, and only at a live
address. Race faults are a separate matter. -/
def CheckCAS : (k : Std.SEOpD16 ⊕ Atomic.Op) → Ref.TyDen (Std.base 𝔸) (Atomic.sig.esrc k) →
    RA.View 𝔸 → Mem 𝔸 → Prop
  | .inr .cas, (l, w, _), V, m => ∀ h, m.val l = some ⟨h⟩ → LastMismatch h (V.ts l) w
  | _, _, _, _ => True

end Silmaril.SSA.MixedSCBounds
