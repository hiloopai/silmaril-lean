module

public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Finset.Image

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Nom/FinPerm.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA.Nom

open Equiv

variable {𝔸 : Type*}

theorem proof_finite_mul {π σ : Perm 𝔸} (hπ : {a | π a ≠ a}.Finite) (hσ : {a | σ a ≠ a}.Finite) :
    {a | (π * σ) a ≠ a}.Finite := by
  refine (hπ.union hσ).subset fun a ha => ?_
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
  exact ha (by rw [Perm.mul_apply, h.2, h.1])

theorem proof_finite_inv {π : Perm 𝔸} (hπ : {a | π a ≠ a}.Finite) :
    {a | π⁻¹ a ≠ a}.Finite := by
  refine hπ.subset fun a ha h => ha ?_
  show π⁻¹ a = a
  conv_lhs => rw [← h]
  exact π.symm_apply_apply a

theorem proof_finite_swap [DecidableEq 𝔸] (a b : 𝔸) :
    {c | Equiv.swap a b c ≠ c}.Finite := by
  refine (Set.toFinite {a, b}).subset fun c hc => ?_
  by_contra h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
  exact hc (Equiv.swap_apply_of_ne_of_ne h.1 h.2)

end SSA.Nom
