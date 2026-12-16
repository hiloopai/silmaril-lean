module

public import Silmaril.Proofs.SSA.ContextsComparison.FreeGuard.Runs
public import Silmaril.Proofs.SSA.ContextsComparison.FreeGuard.Typing

/-! # A typed failure of exchange without the no-free guard -/

public section

namespace SSA.ContextsComparison.FreeGuard.Proofs

open Nom Ref SepAlg SSA.Std
open scoped ProdAlg

local instance : SepAlg (Tok ℕ (thr ℕ).Fml) :=
  (inferInstance : NomSepAlg ℕ (Tok ℕ (thr ℕ).Fml)).toSepAlg

/-- The free-first order fails even one-way observational refinement. -/
theorem separated :
    ¬ Pool.ShowsLe (model ℕ).Mt (thr ℕ).sem {1, 2}
      (freeFirst.den args) (havocFirst.den args) (heap, emp) := by
  intro h
  rw [den_havocFirst, den_freeFirst] at h
  have hk : 1 ∈ ({1, 2} : Finset ℕ) := by simp
  have hl : 2 ∈ ({1, 2} : Finset ℕ) := by simp
  have ne : (1 : ℕ) ≠ 2 := by decide
  have s : Supports (↑({1, 2} : Finset ℕ) : Set ℕ) (Tree.ret PUnit.unit : HeapInterference.Code ℕ) :=
    fun π _ => Tree.smul_ret π ()
  apply not_refNom hk hl ne
  exact h.refNom Heap.w1 mt_equivariant mt_noInvent (thr ℕ).sem_smul none (Pool.stopOk_empty none)
    (fun _ e => nomatch e) (supp_drop hl (supp_restore hk s)) (supp_restore hk (supp_drop hl s))
    (supp_start hk hl ne)

theorem not_poolEq : ¬ PoolEqAt havocFirst freeFirst input := by
  intro e
  apply separated
  refine (e _ _ inhabited_input {1, 2} ?_ ?_).2
  · rw [args, supp_prod, supp_prod, supp_punit, supp_name, supp_name]
    simp
  · rw [supp_prod, NomSepAlg.supp_emp, Finset.union_empty]
    exact supp_start (by simp) (by simp) (by decide : 1 ≠ 2)

end SSA.ContextsComparison.FreeGuard.Proofs
