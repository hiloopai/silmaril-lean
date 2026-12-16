module

public import Silmaril.SSA.Krishnaswami.Std.Thr.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Std.Thr

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/Thr.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

variable {𝔸 : Type}

namespace Fml

@[simp] theorem smul_body (π : FinPerm 𝔸) (φ : Fml 𝔸) : (π • φ).body = π • φ.body :=
  proof_smul_body π φ

@[simp] theorem smul_lv (π : FinPerm 𝔸) (φ : Fml 𝔸) : (π • φ).lv = φ.lv :=
  proof_smul_lv π φ

theorem smul_mk (π : FinPerm 𝔸) (b : Body 𝔸) (n : ℕ) : π • (⟨b, n⟩ : Fml 𝔸) = ⟨π • b, n⟩ := rfl

end Fml

variable [DecidableEq 𝔸] [Infinite 𝔸]

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem smul_statePart (π : FinPerm 𝔸) (h : Heap 𝔸) : π • statePart h = statePart (π • h) :=
  proof_smul_statePart π h

theorem Body.mem_sem_emp {p : Part 𝔸 (Heap 𝔸) (Fml 𝔸)} : p ∈ Body.emp.sem ↔ p = SepAlg.emp :=
  Body.proof_mem_sem_emp

theorem Body.mem_sem_pt {l : 𝔸} {v : Val 𝔸} {p : Part 𝔸 (Heap 𝔸) (Fml 𝔸)} :
    p ∈ (Body.pt l v).sem ↔ p = statePart (Heap.single l v) :=
  Body.proof_mem_sem_pt

theorem Body.mem_sem_ptAny {l : 𝔸} {p : Part 𝔸 (Heap 𝔸) (Fml 𝔸)} :
    p ∈ (Body.ptAny l).sem ↔ ∃ v, p = statePart (Heap.single l v) := Iff.rfl

theorem Body.mem_sem_star {φ ψ : Body 𝔸} {p : Part 𝔸 (Heap 𝔸) (Fml 𝔸)} :
    p ∈ (Body.star φ ψ).sem ↔ ∃ p₁ p₂, p₁ ∈ φ.sem ∧ p₂ ∈ ψ.sem ∧ Join p₁ p₂ p := Iff.rfl

theorem Body.mem_sem_lock {q : ℚ} {hq : 0 < q} {hq' : q ≤ 1} {ℓ : 𝔸} {R : Body 𝔸} {n : ℕ}
    {p : Part 𝔸 (Heap 𝔸) (Fml 𝔸)} :
    p ∈ (Body.lock q hq hq' ℓ R n).sem ↔ p = SSA.cell (Heap 𝔸) ℓ (lockCell q hq hq' R n) :=
  Body.proof_mem_sem_lock

theorem Body.mem_sem_hdl {a : 𝔸} {Q : Body 𝔸} {n : ℕ} {p : Part 𝔸 (Heap 𝔸) (Fml 𝔸)} :
    p ∈ (Body.hdl a Q n).sem ↔ p = SSA.hdl (Heap 𝔸) a ⟨Q, n⟩ :=
  Body.proof_mem_sem_hdl

/-- The meaning of a formula is equivariant. -/
theorem Body.sem_smul (π : FinPerm 𝔸) : (φ : Body 𝔸) → (p : Part 𝔸 (Heap 𝔸) (Fml 𝔸)) →
    p ∈ φ.sem → π • p ∈ (π • φ).sem :=
  Body.proof_sem_smul π

/-! ## Every formula is precise -/

/-- Every formula is precise: a part has at most one part in the meaning of the formula. -/
theorem Body.precise : (φ : Body 𝔸) → ∀ z p p', p ∈ φ.sem → p' ∈ φ.sem → Sub p z → Sub p' z →
    p = p' :=
  Body.proof_precise

/-- Every formula is precise. -/
theorem precise (φ : Fml 𝔸) : Precise Fml.sem φ := Body.precise φ.body

/-! ## No formula has a held cell -/

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem noHeld_statePart (h : Heap 𝔸) : NoHeld (statePart h) :=
  proof_noHeld_statePart h

/-- No part in the meaning of a formula has a held cell. -/
theorem Body.noHeld : (φ : Body 𝔸) → ∀ p ∈ φ.sem, NoHeld p :=
  Body.proof_noHeld

/-- No part in the meaning of a formula has a held cell. -/
theorem noHeld (φ : Fml 𝔸) : ∀ p ∈ φ.sem, NoHeld p := Body.noHeld φ.body

/-! ## The model of threads -/

variable (𝔸) in
/-- The model of threads of the standard model. -/
@[reducible] def thr : Ref.ThrModel (model 𝔸) where
  Fml := Fml 𝔸
  sem := Fml.sem
  sem_smul := fun π φ p hp => Body.sem_smul π φ.body p hp
  lvl := Fml.lv
  lvl_smul := fun _ _ => rfl
  tid := SBase.tid
  tidN := ⟨fun a => a, fun x => x, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  lck := SBase.lck
  lckN := ⟨fun a => a, fun x => x, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

instance : Nonempty (thr 𝔸).Fml := ⟨⟨.emp, 0⟩⟩

/-- Every formula of the model of threads is precise. -/
theorem thr_precise (φ : (thr 𝔸).Fml) : Precise (thr 𝔸).sem φ := precise φ

/-- No formula of the model of threads has a held cell. -/
theorem thr_noHeld (φ : (thr 𝔸).Fml) : ∀ p ∈ (thr 𝔸).sem φ, NoHeld p := noHeld φ

end Std

end SSA
