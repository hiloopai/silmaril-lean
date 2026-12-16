module

public import Silmaril.SSA.Krishnaswami.Std.Thr.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/Thr.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

variable {𝔸 : Type}

namespace Fml

@[local simp] theorem proof_smul_body (π : FinPerm 𝔸) (φ : Fml 𝔸) : (π • φ).body = π • φ.body := rfl

@[local simp] theorem proof_smul_lv (π : FinPerm 𝔸) (φ : Fml 𝔸) : (π • φ).lv = φ.lv := rfl

end Fml

variable [DecidableEq 𝔸] [Infinite 𝔸]

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem proof_smul_statePart (π : FinPerm 𝔸) (h : Heap 𝔸) : π • statePart h = statePart (π • h) := by
  show (π • h, π • (FMap.empty : FMap 𝔸 (Excl (Fml 𝔸))),
    π • (FMap.empty : FMap 𝔸 (LCell (Fml 𝔸))), π • (FMap.empty : FMap 𝔸 (Excl (Fml 𝔸)))) = _
  rw [FMap.smul_empty, FMap.smul_empty]
  rfl

theorem Body.proof_mem_sem_emp {p : Part 𝔸 (Heap 𝔸) (Fml 𝔸)} : p ∈ Body.emp.sem ↔ p = SepAlg.emp :=
  Iff.rfl

theorem Body.proof_mem_sem_pt {l : 𝔸} {v : Val 𝔸} {p : Part 𝔸 (Heap 𝔸) (Fml 𝔸)} :
    p ∈ (Body.pt l v).sem ↔ p = statePart (Heap.single l v) := Iff.rfl

theorem Body.proof_mem_sem_lock {q : ℚ} {hq : 0 < q} {hq' : q ≤ 1} {ℓ : 𝔸} {R : Body 𝔸} {n : ℕ}
    {p : Part 𝔸 (Heap 𝔸) (Fml 𝔸)} :
    p ∈ (Body.lock q hq hq' ℓ R n).sem ↔ p = SSA.cell (Heap 𝔸) ℓ (lockCell q hq hq' R n) :=
  Iff.rfl

theorem Body.proof_mem_sem_hdl {a : 𝔸} {Q : Body 𝔸} {n : ℕ} {p : Part 𝔸 (Heap 𝔸) (Fml 𝔸)} :
    p ∈ (Body.hdl a Q n).sem ↔ p = SSA.hdl (Heap 𝔸) a ⟨Q, n⟩ := Iff.rfl

theorem Body.proof_sem_smul (π : FinPerm 𝔸) : (φ : Body 𝔸) → (p : Part 𝔸 (Heap 𝔸) (Fml 𝔸)) →
    p ∈ φ.sem → π • p ∈ (π • φ).sem
  | .emp, p, hp => by
      obtain rfl := Body.proof_mem_sem_emp.1 hp
      exact NomSepAlg.smul_emp π
  | .pt l v, p, hp => by
      obtain rfl := Body.proof_mem_sem_pt.1 hp
      show π • statePart (Heap.single l v) = statePart (Heap.single (π l) (π • v))
      rw [proof_smul_statePart, Heap.smul_single]
  | .ptAny l, p, hp => by
      obtain ⟨v, rfl⟩ := hp
      refine ⟨π • v, ?_⟩
      rw [proof_smul_statePart, Heap.smul_single]
  | .star φ ψ, _, ⟨p, p', hp, hp', hj⟩ =>
      ⟨π • p, π • p', Body.proof_sem_smul π φ p hp, Body.proof_sem_smul π ψ p' hp', NomSepAlg.join_smul π hj⟩
  | .lock q hq hq' ℓ R n, p, hp => by
      obtain rfl := Body.proof_mem_sem_lock.1 hp
      show π • SSA.cell (Heap 𝔸) ℓ (lockCell q hq hq' R n) =
        SSA.cell (Heap 𝔸) (π ℓ) (lockCell q hq hq' (π • R) n)
      rw [SSA.smul_cell]
      rfl
  | .hdl a Q n, p, hp => by
      obtain rfl := Body.proof_mem_sem_hdl.1 hp
      show π • SSA.hdl (Heap 𝔸) a (⟨Q, n⟩ : Fml 𝔸) = SSA.hdl (Heap 𝔸) (π a) ⟨π • Q, n⟩
      rw [SSA.smul_hdl]
      rfl

theorem Body.proof_precise : (φ : Body 𝔸) → ∀ z p p', p ∈ φ.sem → p' ∈ φ.sem → Sub p z → Sub p' z →
    p = p'
  | .emp, _, _, _, hp, hp', _, _ => (Body.proof_mem_sem_emp.1 hp).trans (Body.proof_mem_sem_emp.1 hp').symm
  | .pt _ _, _, _, _, hp, hp', _, _ => (Body.proof_mem_sem_pt.1 hp).trans (Body.proof_mem_sem_pt.1 hp').symm
  | .ptAny l, z, p, p', hp, hp', hs, hs' => by
      obtain ⟨v, rfl⟩ := hp
      obtain ⟨v', rfl⟩ := hp'
      obtain ⟨r, hr⟩ := hs.fst
      obtain ⟨r', hr'⟩ := hs'.fst
      have e := Heap.join_val (join_comm hr) (single_val_self l v)
      have e' := Heap.join_val (join_comm hr') (single_val_self l v')
      rw [Option.some.inj (e.symm.trans e')]
  | .star φ ψ, z, _, _, ⟨p₁, p₂, h₁, h₂, hj⟩, ⟨p₁', p₂', h₁', h₂', hj'⟩, hs, hs' => by
      have e₁ := Body.proof_precise φ z p₁ p₁' h₁ h₁' ((Sub.of_join_left hj).trans hs)
        ((Sub.of_join_left hj').trans hs')
      have e₂ := Body.proof_precise ψ z p₂ p₂' h₂ h₂' ((Sub.of_join_right hj).trans hs)
        ((Sub.of_join_right hj').trans hs')
      subst e₁ e₂
      exact join_func hj hj'
  | .lock _ _ _ _ _ _, _, _, _, hp, hp', _, _ =>
      (Body.proof_mem_sem_lock.1 hp).trans (Body.proof_mem_sem_lock.1 hp').symm
  | .hdl _ _ _, _, _, _, hp, hp', _, _ =>
      (Body.proof_mem_sem_hdl.1 hp).trans (Body.proof_mem_sem_hdl.1 hp').symm

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem proof_noHeld_statePart (h : Heap 𝔸) : NoHeld (statePart h) := fun _ _ e => by cases e

theorem Body.proof_noHeld : (φ : Body 𝔸) → ∀ p ∈ φ.sem, NoHeld p
  | .emp, p, hp => by
      obtain rfl := Body.proof_mem_sem_emp.1 hp
      exact fun _ _ e => by cases e
  | .pt l v, p, hp => by
      obtain rfl := Body.proof_mem_sem_pt.1 hp
      exact proof_noHeld_statePart _
  | .ptAny l, p, hp => by
      obtain ⟨v, rfl⟩ := hp
      exact proof_noHeld_statePart _
  | .star φ ψ, p, ⟨p₁, p₂, h₁, h₂, hj⟩ => fun ℓ c e => by
      have h := hj.2.2.1 ℓ
      rw [e] at h
      cases e₁ : p₁.2.2.1.val ℓ with
      | none =>
        rw [e₁] at h
        exact Body.proof_noHeld ψ p₂ h₂ ℓ c (OJoin.none_left_iff.1 h).symm
      | some c₁ =>
        cases e₂ : p₂.2.2.1.val ℓ with
        | none =>
          rw [e₁, e₂] at h
          obtain rfl : c = c₁ := Option.some.inj (OJoin.none_right_iff.1 h)
          exact Body.proof_noHeld φ p₁ h₁ ℓ c e₁
        | some c₂ =>
          rw [e₁, e₂] at h
          obtain ⟨-, -, -, -, h5⟩ := OJoin.some_iff.1 h
          rw [h5, Body.proof_noHeld φ p₁ h₁ ℓ c₁ e₁, Body.proof_noHeld ψ p₂ h₂ ℓ c₂ e₂]
          rfl
  | .lock q hq hq' ℓ R n, p, hp => fun ℓ' c e => by
      obtain rfl := Body.proof_mem_sem_lock.1 hp
      have e' : (FMap.single ℓ (lockCell q hq hq' R n)).val ℓ' = some c := e
      rw [FMap.val_single] at e'
      by_cases hℓ : ℓ' = ℓ
      · rw [ite_eq_left hℓ] at e'
        rw [← Option.some.inj e']
        rfl
      · rw [ite_eq_right hℓ] at e'
        cases e'
  | .hdl a Q n, p, hp => by
      obtain rfl := Body.proof_mem_sem_hdl.1 hp
      exact fun _ _ e => by cases e

end Std

end SSA
