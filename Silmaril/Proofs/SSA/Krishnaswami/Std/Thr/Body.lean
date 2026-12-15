module

public import Silmaril.SSA.Krishnaswami.Std.Thr.Body.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/Thr.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

variable {𝔸 : Type}

namespace Body

variable [DecidableEq 𝔸]

theorem proof_smul_eq_self {π : FinPerm 𝔸} : (φ : Body 𝔸) → (∀ a ∈ φ.names, π a = a) → π • φ = φ
  | .emp, _ => rfl
  | .pt l v, h => by
      rw [smul_pt, h l (Finset.mem_insert_self _ _),
        Val.smul_eq_self fun a ha => h a (Finset.mem_insert_of_mem ha)]
  | .ptAny l, h => by rw [smul_ptAny, h l (Finset.mem_singleton_self l)]
  | .star φ ψ, h => by
      rw [smul_star, proof_smul_eq_self φ fun a ha => h a (Finset.mem_union_left _ ha),
        proof_smul_eq_self ψ fun a ha => h a (Finset.mem_union_right _ ha)]
  | .lock q hq hq' ℓ R n, h => by
      rw [smul_lock, h ℓ (Finset.mem_insert_self _ _),
        proof_smul_eq_self R fun a ha => h a (Finset.mem_insert_of_mem ha)]
  | .hdl a Q n, h => by
      rw [smul_hdl, h a (Finset.mem_insert_self _ _),
        proof_smul_eq_self Q fun b hb => h b (Finset.mem_insert_of_mem hb)]

omit [DecidableEq 𝔸] in
theorem proof_one_smul' : (φ : Body 𝔸) → (1 : FinPerm 𝔸) • φ = φ
  | .emp => rfl
  | .pt l v => by rw [smul_pt, FinPerm.one_apply, one_smul]
  | .ptAny l => rfl
  | .star φ ψ => by rw [smul_star, proof_one_smul' φ, proof_one_smul' ψ]
  | .lock q hq hq' ℓ R n => by rw [smul_lock, FinPerm.one_apply, proof_one_smul' R]
  | .hdl a Q n => by rw [smul_hdl, FinPerm.one_apply, proof_one_smul' Q]

omit [DecidableEq 𝔸] in
theorem proof_mul_smul' (π σ : FinPerm 𝔸) : (φ : Body 𝔸) → (π * σ) • φ = π • σ • φ
  | .emp => rfl
  | .pt l v => by rw [smul_pt, smul_pt, smul_pt, FinPerm.mul_apply, mul_smul]
  | .ptAny l => rfl
  | .star φ ψ => by rw [smul_star, smul_star, smul_star, proof_mul_smul' π σ φ, proof_mul_smul' π σ ψ]
  | .lock q hq hq' ℓ R n => by
      rw [smul_lock, smul_lock, smul_lock, FinPerm.mul_apply, proof_mul_smul' π σ R]
  | .hdl a Q n => by rw [smul_hdl, smul_hdl, smul_hdl, FinPerm.mul_apply, proof_mul_smul' π σ Q]

end Body

end Std

end SSA
