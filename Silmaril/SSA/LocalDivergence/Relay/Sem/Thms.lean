module

public import Silmaril.SSA.LocalDivergence.Relay.Nominal.Thms
public import Silmaril.SSA.LocalDivergence.Relay.Sem.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Relay.Sem

/-!
# Precision and equivariance of the relay

The exclusive register determines the message and its attachment. Shares of
a credential lock agree on the credit even when several credits would permit
the requested level. These facts give precision in Neel Krishnaswami's pool
calculus. See NOTICES/KrishnaswamiSSA for attribution and source revision.
-/

public section
namespace SSA.LocalDivergence.Relay
open Nom SepAlg
open scoped ProdAlg

/-! ## Splitting and identifying resources -/

@[simp] theorem fraction_zero (b : Bool) (f : Formula) :
    fraction 0 b f = LCell.full b f := by simp [fraction, LCell.full]

@[simp] theorem setHeld_fraction (i : ℕ) (b b' : Bool) (f : Formula) :
    (fraction i b f).setHeld b' = fraction i b' f := rfl

/-- One half retains the held bit, and the other is unheld. -/
theorem join_fraction (ℓ : ℤ) (i : ℕ) (b : Bool) (f : Formula) :
    Join (cell World ℓ (fraction (i + 1) b f)) (cell World ℓ (fraction (i + 1) false f))
      (cell World ℓ (fraction i b f)) :=
  Proofs.join_fraction ℓ i b f

theorem join_handling (wire : ℤ) (i : ℕ) :
    Join (handling wire (i + 1) false) (handling wire (i + 1) false) (handling wire i false) :=
  join_fraction wire i false .channel

theorem join_seal (y : ℤ) (c : Credit) (i : ℕ) :
    Join (sealPart y c (i + 1)) (sealPart y c (i + 1)) (sealPart y c i) :=
  join_fraction y i false (.credential c)

theorem seal_agree {y : ℤ} {c d : Credit} {i j : ℕ} {z : PartR}
    (hc : Sub (sealPart y c i) z) (hd : Sub (sealPart y d j) z) : c = d :=
  Proofs.seal_agree hc hd

@[simp] theorem attachment_fst (m : Msg) : (attachment m).1 = none := by cases m <;> rfl

theorem join_payload (m : Msg) :
    Join ((some ⟨m⟩, emp) : PartR) (attachment m) (payload m) := by
  refine ⟨?_, join_comm (join_emp _)⟩
  cases m <;> rfl

theorem attachment_sub_payload (m : Msg) : Sub (attachment m) (payload m) :=
  Sub.of_join_right (join_payload m)

theorem payload_sub {m : Msg} {z : PartR} (h : Sub (payload m) z) : z.1 = some ⟨m⟩ :=
  Proofs.payload_sub h

/-- Each relay formula selects at most one subpart of any given part. -/
theorem precise (f : Formula) : Precise sem f :=
  Proofs.precise f

/-! ## Renaming and least support -/

section Action
variable (π : FinPerm ℤ)

@[simp] theorem permits_smul (c : Credit) (x : ℤ) (n : ℕ) :
    permits (π • c) (π x) n ↔ permits c x n :=
  Proofs.permits_smul π c x n

@[simp] theorem smul_fraction (i : ℕ) (b : Bool) (f : Formula) :
    π • fraction i b f = fraction i b (π • f) := rfl

@[simp] theorem smul_handling (wire : ℤ) (i : ℕ) (b : Bool) :
    π • handling wire i b = handling (π wire) i b :=
  smul_cell π _ _

@[simp] theorem smul_seal (y : ℤ) (c : Credit) (i : ℕ) :
    π • sealPart y c i = sealPart (π y) (π • c) i :=
  smul_cell π _ _

@[simp] theorem smul_badge (ℓ y x : ℤ) (n : ℕ) :
    π • badge ℓ y x n = badge (π ℓ) (π y) (π x) n :=
  smul_cell π _ _

@[simp] theorem smul_attachment (m : Msg) : π • attachment m = attachment (π • m) :=
  Proofs.smul_attachment π m

@[simp] theorem smul_payload (m : Msg) : π • payload m = payload (π • m) :=
  Proofs.smul_payload π m

/-- Renaming a satisfying part preserves satisfaction of the renamed formula. -/
theorem sem_smul (f : Formula) (r : PartR) (h : r ∈ sem f) : π • r ∈ sem (π • f) :=
  Proofs.sem_smul π f r h

end Action

@[simp] theorem supp_fraction (i : ℕ) (b : Bool) (f : Formula) :
    supp (𝔸 := ℤ) (fraction i b f) = supp f :=
  LCell.supp_eq _

@[simp] theorem supp_handling (wire : ℤ) (i : ℕ) (b : Bool) :
    supp (𝔸 := ℤ) (handling wire i b) = {wire} := by
  simp [handling, supp_cell, fraction]

@[simp] theorem supp_seal (y : ℤ) (c : Credit) (i : ℕ) :
    supp (𝔸 := ℤ) (sealPart y c i) = insert y (supp c) := by
  simp [sealPart, supp_cell, fraction]

@[simp] theorem supp_badge (ℓ y x : ℤ) (n : ℕ) :
    supp (𝔸 := ℤ) (badge ℓ y x n) = {ℓ, y, x} := by
  simp [badge, supp_cell]

theorem supp_attachment_subset (m : Msg) : supp (𝔸 := ℤ) (attachment m) ⊆ supp m :=
  supp_map_subset attachment (fun π a => (smul_attachment π a).symm) m

@[simp] theorem supp_payload (m : Msg) : supp (𝔸 := ℤ) (payload m) = supp m := by
  refine Finset.Subset.antisymm (supp_map_subset payload (fun π a => (smul_payload π a).symm) m) ?_
  rw [payload, supp_prod, supp_register]
  exact Finset.subset_union_left

end SSA.LocalDivergence.Relay
