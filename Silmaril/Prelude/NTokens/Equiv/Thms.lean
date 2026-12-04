module

public import Silmaril.Prelude.NTokens.Equiv.Defs
import Silmaril.Proofs.Prelude.NTokens.Equiv
import Silmaril.Prelude.NTokens.Thms

/-! # NTokens: denotational equivalence and normal-form theorems

Proofs are in `Silmaril.Proofs.Prelude.NTokens.Equiv`.
-/

@[expose] public section
namespace Silmaril.NTokens

universe u
variable {τ : Type u}

open Silmaril.Proofs.Prelude.NTokens.Equiv

-- ---------------------------------------------------------------------------
-- The relation
-- ---------------------------------------------------------------------------

/-- `a ≈ b ↔ a.toList = b.toList`. -/
theorem equiv_iff {a b : NTokens τ} : a ≈ b ↔ a.toList = b.toList := Iff.rfl

@[refl] theorem equiv_refl (a : NTokens τ) : a ≈ a := Setoid.refl a

theorem equiv_symm {a b : NTokens τ} (h : a ≈ b) : b ≈ a := Setoid.symm h

theorem equiv_trans {a b c : NTokens τ} (h₁ : a ≈ b) (h₂ : b ≈ c) : a ≈ c :=
  Setoid.trans h₁ h₂

instance : Trans (α := NTokens τ) (· ≈ ·) (· ≈ ·) (· ≈ ·) := ⟨equiv_trans⟩

theorem equiv_of_eq {a b : NTokens τ} (h : a = b) : a ≈ b := h ▸ equiv_refl a

-- ---------------------------------------------------------------------------
-- normalize
-- ---------------------------------------------------------------------------

/-- `normalize t` is always well-formed. -/
theorem normalize_wf (t : NTokens τ) : (normalize t).wf = true :=
  Proofs.Prelude.NTokens.Equiv.normalize_wf t

/-- `normalize t` and `t` denote the same token sequence. -/
theorem normalize_equiv (t : NTokens τ) : normalize t ≈ t :=
  Proofs.Prelude.NTokens.Equiv.normalize_toList_eq t

/-- Applying `normalize` twice is the same as applying it once. -/
theorem normalize_idempotent (t : NTokens τ) : normalize (normalize t) = normalize t :=
  (Proofs.Prelude.NTokens.Equiv.normalize_eq_iff (normalize t) t).mpr
    (Proofs.Prelude.NTokens.Equiv.normalize_toList_eq t)

/-- `a ≈ b ↔ normalize a = normalize b`.

    Two token trees have the same canonical form iff they denote the same token sequence.
    This holds for **all** trees, including ill-formed ones (wrong cache). -/
theorem equiv_iff_normalize_eq {a b : NTokens τ} : a ≈ b ↔ normalize a = normalize b :=
  equiv_iff.trans (Proofs.Prelude.NTokens.Equiv.normalize_eq_iff a b).symm

-- ---------------------------------------------------------------------------
-- Congruences via equivalence
-- ---------------------------------------------------------------------------

/-- Well-formed trees with equal `toList` have equal `tokenCount`. -/
theorem tokenCount_eq_of_equiv {a b : NTokens τ} (ha : a.wf = true) (hb : b.wf = true)
    (h : a ≈ b) : a.tokenCount = b.tokenCount := by
  rw [← toList_length ha, ← toList_length hb, equiv_iff.mp h]

/-- Well-formed trees with equal `toList` give the same result at every token index. -/
theorem get?_eq_of_equiv {a b : NTokens τ} (ha : a.wf = true) (hb : b.wf = true)
    (h : a ≈ b) (k : Nat) : a.get? k = b.get? k := by
  rw [get?_spec ha, get?_spec hb, equiv_iff.mp h]

end Silmaril.NTokens
