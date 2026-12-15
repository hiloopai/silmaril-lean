module

public import Silmaril.SSA.Krishnaswami.Model.HeapMachine.Part1.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/HeapMachine.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸]

open Heap

variable [Infinite 𝔸]

theorem proof_mem_supp_ptFam (l : 𝔸) (n : ℕ) : l ∈ supp (𝔸 := 𝔸) (ptFam l n) := by
  by_contra hl
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (insert l (supp (𝔸 := 𝔸) (ptFam l n)))
  rw [Finset.mem_insert, not_or] at hc
  have hfix : FinPerm.swap l c • ptFam l n = ptFam l n := smul_eq_of_fixes_supp fun b hb =>
    FinPerm.swap_apply_of_ne_of_ne (fun e => hl (e ▸ hb)) (fun e => hc.2 (e ▸ hb))
  have hsat : (FinPerm.swap l c • ptFam l n).sat () = {Heap.single c (Val.num n)} := by
    rw [Fam.smul_sat]
    show FinPerm.swap l c • ({Heap.single l (Val.num n)} : Set (Heap 𝔸)) = _
    rw [Set.smul_set_singleton, Heap.smul_single, FinPerm.swap_apply_left]
    rfl
  rw [hfix] at hsat
  have e : Heap.single l (Val.num n) = Heap.single c (Val.num n) :=
    Set.singleton_eq_singleton_iff.1 hsat
  have hd : l ∈ (Heap.single c (Val.num n)).dom := by
    rw [← e]
    exact Finset.mem_singleton_self _
  exact hc.1 (Finset.mem_singleton.1 hd).symm

theorem proof_inhale_not_local (l : 𝔸) (n : ℕ) :
    ¬ ((heapMachine 𝔸).withGhost (fun _ : Unit => Unit)).LocalAct
      ⟨.inr (.inhale ()), ptFam l n⟩ := by
  intro H
  have hsupp : supp (𝔸 := 𝔸) ((), Heap.single l (Val.num n)) \ supp (ptFam l n) = ∅ := by
    rw [Finset.sdiff_eq_empty_iff_subset, supp_prod, Heap.supp_single, supp_unit, Val.supp_num,
      Finset.empty_union]
    exact Finset.insert_subset (proof_mem_supp_ptFam l n) (Finset.empty_subset _)
  have hmem : Res.mk ∅ ((), Heap.single l (Val.num n)) ∈
      inhaleSet (ptFam l n) (emp : Heap 𝔸) :=
    ⟨(), Heap.single l (Val.num n), Heap.single l (Val.num n), rfl, join_comm (join_emp _),
      by rw [hsupp]; exact Finset.disjoint_empty_left _, by rw [hsupp]⟩
  obtain ⟨w₂', O₂, hj, -, -⟩ := H.move (h := emp) (g := emp) (w := emp) (B := ∅) (b := ())
    (w' := Heap.single l (Val.num n)) (h' := Heap.single l (Val.num n))
    (g₂ := Heap.single l (Val.num n)) (w₂ := Heap.single l (Val.num n))
    (Option.some_ne_none _) (join_emp _) rfl hmem
    (Finset.empty_subset _) (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
    (join_emp _) (join_comm (join_emp _)) (Finset.disjoint_empty_left _)
  exact Finset.disjoint_left.1 hj.1 (Finset.mem_singleton_self _) (Finset.mem_singleton_self _)

end SSA
