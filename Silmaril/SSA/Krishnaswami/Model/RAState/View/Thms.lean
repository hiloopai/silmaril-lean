module

public import Silmaril.SSA.Krishnaswami.Model.RAState.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Model.RAState.View

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/RAState.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA.RA

open Nom SepAlg

section Opt

variable {𝔸 : Type*} {X : Type*} [Nominal 𝔸 X]

omit [Nominal 𝔸 X] in
theorem inv_not_mem {π : FinPerm 𝔸} {s : Finset 𝔸} (hπ : ∀ a ∈ s, π a = a) {a : 𝔸}
    (ha : a ∉ s) : π⁻¹ a ∉ s :=
  proof_inv_not_mem hπ ha

theorem smul_some_inj {π : FinPerm 𝔸} {x y : X} (h : π • (some x) = some y) : π • x = y :=
  Option.some.inj h

end Opt

namespace View

variable {𝔸 : Type}

theorem ext_ts {V V' : View 𝔸} (e : V.ts = V'.ts) : V = V' :=
  proof_ext_ts e

@[simp] theorem smul_ts (π : FinPerm 𝔸) (V : View 𝔸) (a : 𝔸) : (π • V).ts a = V.ts (π⁻¹ a) :=
  proof_smul_ts π V a

theorem smul_ts_apply (π : FinPerm 𝔸) (V : View 𝔸) (a : 𝔸) : (π • V).ts (π a) = V.ts a := by
  rw [smul_ts, FinPerm.inv_apply_self]

/-- A permutation that fixes the locations at which a view is not `0` fixes the view. -/
theorem smul_eq_self {π : FinPerm 𝔸} {V : View 𝔸} {s : Finset 𝔸} (hs : ∀ a, V.ts a ≠ 0 → a ∈ s)
    (hπ : ∀ a ∈ s, π a = a) : π • V = V :=
  proof_smul_eq_self hs hπ

instance : Nominal 𝔸 (View 𝔸) where
  one_smul V := ext_ts (funext fun a => by rw [smul_ts, inv_one, FinPerm.one_apply])
  mul_smul π σ V := ext_ts (funext fun a => by
    rw [smul_ts, smul_ts, smul_ts, mul_inv_rev, FinPerm.mul_apply])
  exists_supports V := by
    obtain ⟨s, hs⟩ := V.fin
    exact ⟨s, fun π hπ => smul_eq_self hs fun a ha => hπ a (Finset.mem_coe.2 ha)⟩

@[simp] theorem zero_ts (a : 𝔸) : (zero : View 𝔸).ts a = 0 :=
  proof_zero_ts a

theorem smul_zero (π : FinPerm 𝔸) : π • (zero : View 𝔸) = zero := rfl

variable [DecidableEq 𝔸]

theorem set_ts (V : View 𝔸) (x : 𝔸) (t : ℕ) (a : 𝔸) :
    (V.set x t).ts a = if a = x then t else V.ts a :=
  proof_set_ts V x t a

@[simp] theorem set_ts_self (V : View 𝔸) (x : 𝔸) (t : ℕ) : (V.set x t).ts x = t :=
  proof_set_ts_self V x t

theorem set_ts_ne (V : View 𝔸) {x a : 𝔸} (t : ℕ) (h : a ≠ x) : (V.set x t).ts a = V.ts a :=
  ifn h

@[simp] theorem sup_ts (V V' : View 𝔸) (a : 𝔸) : (V ⊔ V').ts a = max (V.ts a) (V'.ts a) :=
  proof_sup_ts V V' a

theorem smul_set (π : FinPerm 𝔸) (V : View 𝔸) (x : 𝔸) (t : ℕ) :
    π • V.set x t = (π • V).set (π x) t :=
  proof_smul_set π V x t

theorem smul_sup (π : FinPerm 𝔸) (V V' : View 𝔸) : π • (V ⊔ V') = π • V ⊔ π • V' := rfl

end View

end SSA.RA
