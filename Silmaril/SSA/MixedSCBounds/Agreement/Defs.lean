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

/-- Only three operations read an atomic history. Ordinary actions and
fresh allocation need no condition on unrelated locations. -/
def historyAddr : (k : Std.SEOpD16 ⊕ Atomic.Op) → Ref.TyDen (Std.base 𝔸) (Atomic.sig.esrc k) → Option 𝔸
  | .inr .cas, v => some v.1
  | .inr .xchg, v => some v.1
  | .inr .unshare, l => some l
  | _, _ => none

end Silmaril.SSA.MixedSCBounds
