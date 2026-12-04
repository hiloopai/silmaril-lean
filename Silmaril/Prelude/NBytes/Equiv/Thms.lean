module

public import Silmaril.Prelude.NBytes.Equiv.Defs
import Silmaril.Proofs.Prelude.NBytes.Equiv
import Silmaril.Prelude.NBytes.Thms

/-! # NBytes: denotational equivalence and normal-form theorems

Proofs are in `Silmaril.Proofs.Prelude.NBytes.Equiv`.
-/

@[expose] public section
namespace Silmaril.NBytes

open Silmaril.Proofs.Prelude.NBytes.Equiv

-- ---------------------------------------------------------------------------
-- The relation
-- ---------------------------------------------------------------------------

/-- `NBytes.Equiv a b ↔ a.toList = b.toList`. -/
theorem equiv_iff {a b : NBytes} : NBytes.Equiv a b ↔ a.toList = b.toList := Iff.rfl

@[refl] theorem equiv_refl (a : NBytes) : NBytes.Equiv a a := rfl

theorem equiv_symm {a b : NBytes} (h : NBytes.Equiv a b) : NBytes.Equiv b a := h.symm

theorem equiv_trans {a b c : NBytes} (h₁ : NBytes.Equiv a b) (h₂ : NBytes.Equiv b c) :
    NBytes.Equiv a c := h₁.trans h₂

theorem equiv_of_eq {a b : NBytes} (h : a = b) : NBytes.Equiv a b := congrArg _ h

-- ---------------------------------------------------------------------------
-- normalize
-- ---------------------------------------------------------------------------

/-- `normalize t` is always well-formed. -/
theorem normalize_wf (t : NBytes) : (normalize t).wf = true :=
  Proofs.Prelude.NBytes.Equiv.normalize_wf t

/-- `normalize t` and `t` denote the same byte sequence. -/
theorem normalize_equiv (t : NBytes) : NBytes.Equiv (normalize t) t :=
  Proofs.Prelude.NBytes.Equiv.normalize_toList_eq t

/-- Applying `normalize` twice is the same as applying it once. -/
theorem normalize_idempotent (t : NBytes) : normalize (normalize t) = normalize t :=
  (Proofs.Prelude.NBytes.Equiv.normalize_eq_iff (normalize t) t).mpr
    (Proofs.Prelude.NBytes.Equiv.normalize_toList_eq t)

/-- `NBytes.Equiv a b ↔ normalize a = normalize b`.

    Two byte trees have the same canonical form iff they denote the same byte sequence.
    This holds for **all** trees, including ill-formed ones (wrong cache). -/
theorem equiv_iff_normalize_eq {a b : NBytes} :
    NBytes.Equiv a b ↔ normalize a = normalize b :=
  equiv_iff.trans (Proofs.Prelude.NBytes.Equiv.normalize_eq_iff a b).symm

-- ---------------------------------------------------------------------------
-- Congruences via equivalence
-- ---------------------------------------------------------------------------

/-- Well-formed trees with equal `toList` have equal `byteLen`. -/
theorem byteLen_eq_of_equiv {a b : NBytes} (ha : a.wf = true) (hb : b.wf = true)
    (h : NBytes.Equiv a b) : a.byteLen = b.byteLen := by
  rw [← toList_length ha, ← toList_length hb, equiv_iff.mp h]

/-- Well-formed trees with equal `toList` give the same result at every byte offset. -/
theorem get?_eq_of_equiv {a b : NBytes} (ha : a.wf = true) (hb : b.wf = true)
    (h : NBytes.Equiv a b) (i : Nat) : a.get? i = b.get? i := by
  rw [get?_spec ha, get?_spec hb, equiv_iff.mp h]

end Silmaril.NBytes
