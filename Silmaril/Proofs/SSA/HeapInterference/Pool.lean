module

public import Silmaril.SSA.HeapInterference.Trees
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridgeOrder.Thms

public section

namespace SSA.HeapInterference.Proofs

open Nom SepAlg Ref SSA.Std
open scoped ProdAlg Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem waiting_support (l : 𝔸) : Supports (↑({l} : Finset 𝔸) : Set 𝔸) (waiting l) := by
  have ha : Supports (↑({l} : Finset 𝔸) : Set 𝔸)
      (Tree.op (inhaleA .unit (ptF l (.num 0)))) :=
    Machine.supports_inhaleT (family_support l (some 0))
  intro π hπ
  exact Prod.ext (ha π hπ) (Prod.ext (NomSepAlg.smul_emp π) (NomSepAlg.smul_emp π))

theorem not_refNom (l : 𝔸) (p : Option ℕ) (h : Heap 𝔸) (k c : Code 𝔸)
    (hh : h ∈ (family l p).sat .unit)
    (hk : Supports (↑({l} : Finset 𝔸) : Set 𝔸) k)
    (hc : ¬ (model 𝔸).Mt.ACovers (opponent 𝔸) {l} c h (waiting l) (holding l)) :
    ¬ (model 𝔸).Mt.RefNom {l} (giveUp l p k) c h := by
  intro hr
  apply hc
  apply hr.covers (opponent 𝔸) {l} (waiting l) (Finset.Subset.refl _)
    (Machine.threadEnv_named mt_equivariant mt_noInvent Heap.w1 (by simp [supp_emp]))
    (waiting_support l) ⟨_, join_emp h⟩
  exact Machine.aCovers_iff.mpr ⟨_, _, _, _, interference l p h k {l} hh hk⟩

theorem not_showsLe (l : 𝔸) (p : Option ℕ) (h : Heap 𝔸) (k c : Code 𝔸)
    (hf : h ∈ (family l p).sat .unit) (hh : supp h ⊆ {l})
    (hk : Supports (↑({l} : Finset 𝔸) : Set 𝔸) k)
    (hc : Supports (↑({l} : Finset 𝔸) : Set 𝔸) c)
    (no : ¬ (model 𝔸).Mt.ACovers (opponent 𝔸) {l} c h (waiting l) (holding l)) :
    ¬ Pool.ShowsLe (model 𝔸).Mt (thr 𝔸).sem {l}
      (Tree.thrF (giveUp l p k)) (Tree.thrF c) (h, emp) := by
  intro showLe
  apply not_refNom l p h k c hf hk no
  exact showLe.refNom Heap.w1 mt_equivariant mt_noInvent (thr 𝔸).sem_smul none
    (Pool.stopOk_empty none) (fun _ e => nomatch e) (giveUp_support l p hk) hc hh

theorem input_mem (l : 𝔸) (p : Option ℕ) :
    ((Heap.single l (.num (p.getD 0)), emp), Obs.none) ∈
      (liftA (thr 𝔸) (cell 𝔸 p)).sat (PUnit.unit, l) := by
  refine ⟨?_, rfl, rfl⟩
  have hf := family_eq (𝔸 := 𝔸) (PUnit.unit, l) p
  change _ ∈ (((cell 𝔸 p).wk (A := .unit)).fam (PUnit.unit, l)).sat .unit
  rw [hf]
  cases p with
  | none => exact ⟨_, rfl⟩
  | some _ => rfl

theorem release_not_poolEq (l : 𝔸) (p : Option ℕ) {r s : Region 𝔸} {k c : Code 𝔸}
    (hr : r.den (PUnit.unit, l) = Tree.thrF (giveUp l p k))
    (hs : s.den (PUnit.unit, l) = Tree.thrF c)
    (hk : Supports (↑({l} : Finset 𝔸) : Set 𝔸) k)
    (hc : Supports (↑({l} : Finset 𝔸) : Set 𝔸) c)
    (no : ¬ (model 𝔸).Mt.ACovers (opponent 𝔸) {l} c (Heap.single l (.num (p.getD 0)))
      (waiting l) (holding l)) :
    ¬ PoolEqAt r s (liftA (thr 𝔸) (cell 𝔸 p)) := by
  intro eq
  let h := Heap.single l (.num (p.getD 0))
  have hh : supp h ⊆ {l} := by simp [h, Heap.supp_single, Val.supp_num]
  have showLe := (eq _ _ (input_mem l p) {l}
    (by rw [supp_prod, supp_punit, supp_name, Finset.empty_union])
    (by rw [supp_prod, supp_emp, Finset.union_empty]; exact hh)).1
  rw [hr, hs] at showLe
  have hf : h ∈ (family l p).sat .unit := by
    rw [← family_eq (𝔸 := 𝔸) (PUnit.unit, l) p]
    exact (input_mem l p).1
  exact not_showsLe l p h k c hf hh hk hc no showLe

end SSA.HeapInterference.Proofs
