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

/-- `NTokens.Equiv a b ↔ a.toList = b.toList`. -/
theorem equiv_iff {a b : NTokens τ} : NTokens.Equiv a b ↔ a.toList = b.toList := Iff.rfl

@[refl] theorem equiv_refl (a : NTokens τ) : NTokens.Equiv a a := rfl

theorem equiv_symm {a b : NTokens τ} (h : NTokens.Equiv a b) : NTokens.Equiv b a := h.symm

theorem equiv_trans {a b c : NTokens τ}
    (h₁ : NTokens.Equiv a b) (h₂ : NTokens.Equiv b c) : NTokens.Equiv a c := h₁.trans h₂

theorem equiv_of_eq {a b : NTokens τ} (h : a = b) : NTokens.Equiv a b := congrArg _ h

-- ---------------------------------------------------------------------------
-- normalize
-- ---------------------------------------------------------------------------

/-- `normalize t` is always well-formed. -/
theorem normalize_wf (t : NTokens τ) : (normalize t).wf = true :=
  Proofs.Prelude.NTokens.Equiv.normalize_wf t

/-- `normalize t` and `t` denote the same token sequence. -/
theorem normalize_equiv (t : NTokens τ) : NTokens.Equiv (normalize t) t :=
  Proofs.Prelude.NTokens.Equiv.normalize_toList_eq t

/-- Applying `normalize` twice is the same as applying it once. -/
theorem normalize_idempotent (t : NTokens τ) : normalize (normalize t) = normalize t :=
  (Proofs.Prelude.NTokens.Equiv.normalize_eq_iff (normalize t) t).mpr
    (Proofs.Prelude.NTokens.Equiv.normalize_toList_eq t)

/-- `NTokens.Equiv a b ↔ normalize a = normalize b`.

    Two token trees have the same canonical form iff they denote the same token sequence.
    This holds for **all** trees, including ill-formed ones (wrong cache). -/
theorem equiv_iff_normalize_eq {a b : NTokens τ} :
    NTokens.Equiv a b ↔ normalize a = normalize b :=
  equiv_iff.trans (Proofs.Prelude.NTokens.Equiv.normalize_eq_iff a b).symm

-- ---------------------------------------------------------------------------
-- Congruences via equivalence
-- ---------------------------------------------------------------------------

/-- Well-formed trees with equal `toList` have equal `tokenCount`. -/
theorem tokenCount_eq_of_equiv {a b : NTokens τ} (ha : a.wf = true) (hb : b.wf = true)
    (h : NTokens.Equiv a b) : a.tokenCount = b.tokenCount := by
  rw [← toList_length ha, ← toList_length hb, equiv_iff.mp h]

/-- Well-formed trees with equal `toList` give the same result at every token index. -/
theorem get?_eq_of_equiv {a b : NTokens τ} (ha : a.wf = true) (hb : b.wf = true)
    (h : NTokens.Equiv a b) (k : Nat) : a.get? k = b.get? k := by
  rw [get?_spec ha, get?_spec hb, equiv_iff.mp h]

end Silmaril.NTokens
