module

public import Silmaril.SSA.KrishnaswamiDec16.RA.View.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.RA.View

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/View.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom

namespace RA

namespace View

variable {𝔸 : Type}

variable [DecidableEq 𝔸]

/-- A view is below the view with a later timestamp at one location. -/
theorem le_set {V : View 𝔸} {l : 𝔸} {t : ℕ} (h : V.ts l ≤ t) : V ≤ V.set l t :=
  proof_le_set h

/-- Setting a timestamp is monotone in the view. -/
theorem set_le_set {V V' : View 𝔸} (h : V ≤ V') (l : 𝔸) (t : ℕ) : V.set l t ≤ V'.set l t :=
  proof_set_le_set h l t

variable [Infinite 𝔸]

/-- The names of a view are the locations at which it is not `0`. -/
theorem mem_supp {V : View 𝔸} {a : 𝔸} : a ∈ supp (𝔸 := 𝔸) V ↔ V.ts a ≠ 0 :=
  proof_mem_supp

/-- A view is `0` at a location that is not one of its names. -/
theorem ts_eq_zero {V : View 𝔸} {a : 𝔸} (ha : a ∉ supp (𝔸 := 𝔸) V) : V.ts a = 0 := by
  by_contra h
  exact ha (mem_supp.2 h)

theorem supp_zero : supp (𝔸 := 𝔸) (zero : View 𝔸) = ∅ :=
  Finset.eq_empty_of_forall_notMem fun _ ha => mem_supp.1 ha rfl

/-- The names of `V[l ↦ t]` are names of `V`, or `l`. -/
theorem supp_set_subset (V : View 𝔸) (l : 𝔸) (t : ℕ) :
    supp (𝔸 := 𝔸) (V.set l t) ⊆ insert l (supp V) :=
  proof_supp_set_subset V l t

/-- The names of `V` are names of `V[l ↦ t]`, or `l`. -/
theorem supp_subset_set (V : View 𝔸) (l : 𝔸) (t : ℕ) :
    supp (𝔸 := 𝔸) V ⊆ insert l (supp (V.set l t)) :=
  proof_supp_subset_set V l t

/-- The names of a join are names of one of the two views. -/
theorem supp_sup_subset (V V' : View 𝔸) : supp (𝔸 := 𝔸) (V ⊔ V') ⊆ supp V ∪ supp V' :=
  proof_supp_sup_subset V V'

/-- The names of a view that is below are names of the view above. -/
theorem supp_subset_of_le {V V' : View 𝔸} (h : V ≤ V') : supp (𝔸 := 𝔸) V ⊆ supp V' := fun a ha => by
  rw [mem_supp] at ha ⊢
  exact fun e => ha (Nat.le_zero.1 (e ▸ h a))

end View

end RA

end SSA
