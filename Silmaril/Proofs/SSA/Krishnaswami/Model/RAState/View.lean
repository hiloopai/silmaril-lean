module

public import Silmaril.SSA.Krishnaswami.Model.RAState.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/RAState.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA.RA

open Nom SepAlg

section Opt

variable {𝔸 : Type*} {X : Type*} [Nominal 𝔸 X]

omit [Nominal 𝔸 X] in
theorem proof_inv_not_mem {π : FinPerm 𝔸} {s : Finset 𝔸} (hπ : ∀ a ∈ s, π a = a) {a : 𝔸}
    (ha : a ∉ s) : π⁻¹ a ∉ s := fun hin => by
  have e := hπ _ hin
  rw [FinPerm.apply_inv_self] at e
  exact ha (e ▸ hin)

end Opt

namespace View

variable {𝔸 : Type}

theorem proof_ext_ts {V V' : View 𝔸} (e : V.ts = V'.ts) : V = V' := by
  obtain ⟨f, hf⟩ := V
  obtain ⟨f', hf'⟩ := V'
  have e' : f = f' := e
  subst e'
  rfl

@[local simp] theorem proof_smul_ts (π : FinPerm 𝔸) (V : View 𝔸) (a : 𝔸) : (π • V).ts a = V.ts (π⁻¹ a) := rfl

theorem proof_smul_eq_self {π : FinPerm 𝔸} {V : View 𝔸} {s : Finset 𝔸} (hs : ∀ a, V.ts a ≠ 0 → a ∈ s)
    (hπ : ∀ a ∈ s, π a = a) : π • V = V := by
  refine proof_ext_ts (funext fun a => ?_)
  rw [proof_smul_ts]
  by_cases ha : a ∈ s
  · rw [inv_fix (hπ a ha)]
  · have h1 : V.ts a = 0 := by
      by_contra h
      exact ha (hs a h)
    have h2 : V.ts (π⁻¹ a) = 0 := by
      by_contra h
      exact proof_inv_not_mem hπ ha (hs _ h)
    rw [h1, h2]

@[local simp] theorem proof_zero_ts (a : 𝔸) : (zero : View 𝔸).ts a = 0 := rfl

variable [DecidableEq 𝔸]

theorem proof_set_ts (V : View 𝔸) (x : 𝔸) (t : ℕ) (a : 𝔸) :
    (V.set x t).ts a = if a = x then t else V.ts a := rfl

@[local simp] theorem proof_set_ts_self (V : View 𝔸) (x : 𝔸) (t : ℕ) : (V.set x t).ts x = t := ifp rfl

@[local simp] theorem proof_sup_ts (V V' : View 𝔸) (a : 𝔸) : (V ⊔ V').ts a = max (V.ts a) (V'.ts a) := rfl

theorem proof_smul_set (π : FinPerm 𝔸) (V : View 𝔸) (x : 𝔸) (t : ℕ) :
    π • V.set x t = (π • V).set (π x) t := by
  refine proof_ext_ts (funext fun a => ?_)
  rw [proof_smul_ts, proof_set_ts, proof_set_ts, proof_smul_ts]
  by_cases e : a = π x
  · rw [ifp e, ifp (by rw [e, FinPerm.inv_apply_self])]
  · rw [ifn e, ifn fun e' => e (by rw [← e', FinPerm.apply_inv_self])]

end View

end SSA.RA
