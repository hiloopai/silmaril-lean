module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.Thr.Thms
public import Silmaril.SSA.KrishnaswamiTokNamed.Thread.PoolTokNamed.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/TokNamed.lean
   Revision cd7d3314710bc0bb2a140bbb4a6c12b79718d731. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.Std.Proofs

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem Body.toks_smul (π : FinPerm 𝔸) : (φ : Body 𝔸) → π • φ = φ →
    ∀ p : Part 𝔸 (Heap 𝔸) (Fml 𝔸), p ∈ φ.sem → π • p.2 = p.2
  | .emp, _, p, hp => by
      obtain rfl := Body.mem_sem_emp.1 hp
      exact congrArg Prod.snd (NomSepAlg.smul_emp (W := Part 𝔸 (Heap 𝔸) (Fml 𝔸)) π)
  | .pt l v, _, p, hp => by
      obtain rfl := Body.mem_sem_pt.1 hp
      exact congrArg Prod.snd (smul_statePart π (Heap.single l v))
  | .ptAny l, _, p, hp => by
      obtain ⟨v, rfl⟩ := hp
      exact congrArg Prod.snd (smul_statePart π (Heap.single l v))
  | .star φ ψ, he, p, ⟨p₁, p₂, h₁, h₂, hj⟩ => by
      rw [Body.smul_star] at he
      injection he with e₁ e₂
      have j := (NomSepAlg.join_smul π hj).2
      have k : Join p₁.2 p₂.2 p.2 := hj.2
      have i₁ : (π • p₁).2 = p₁.2 := Body.toks_smul π φ e₁ p₁ h₁
      have i₂ : (π • p₂).2 = p₂.2 := Body.toks_smul π ψ e₂ p₂ h₂
      rw [i₁, i₂] at j
      exact join_func j k
  | .lock q hq hq' ℓ R n, he, p, hp => by
      obtain rfl := Body.mem_sem_lock.1 hp
      rw [Body.smul_lock] at he
      injection he with _ e₁ e₂
      have h := SSA.smul_cell (W := Heap 𝔸) π ℓ (lockCell q hq hq' R n)
      have c : π • lockCell q hq hq' R n = lockCell q hq hq' (π • R) n := rfl
      rw [c, e₁, e₂] at h
      exact congrArg Prod.snd h
  | .hdl a Q n, he, p, hp => by
      obtain rfl := Body.mem_sem_hdl.1 hp
      rw [Body.smul_hdl] at he
      injection he with e₁ e₂
      have h := SSA.smul_hdl (W := Heap 𝔸) π a (⟨Q, n⟩ : Fml 𝔸)
      have c : π • (⟨Q, n⟩ : Fml 𝔸) = ⟨π • Q, n⟩ := rfl
      rw [c, e₁, e₂] at h
      exact congrArg Prod.snd h

omit [Infinite 𝔸] in
theorem heap_valSwap : Pool.ValSwap (W := Heap 𝔸) Heap.dom := fun h g _ π hj hπ => by
  have e : (π • g).dom = g.dom := by
    ext a
    rw [Heap.smul_dom, FinPerm.mem_map]
    constructor
    · intro ha
      have h1 := hπ _ ha
      rw [FinPerm.apply_inv_self] at h1
      rw [h1]
      exact ha
    · intro ha
      have h1 : π⁻¹ a = a := by
        have h2 : π⁻¹ (π a) = π⁻¹ a := congrArg (fun b => π⁻¹ b) (hπ a ha)
        rw [FinPerm.inv_apply_self] at h2
        exact h2.symm
      rw [h1]
      exact ha
  exact ⟨Heap.union h (π • g), Heap.join_iff.2 ⟨e ▸ (Heap.join_iff.1 hj).1, rfl⟩⟩

end SSA.Std.Proofs
