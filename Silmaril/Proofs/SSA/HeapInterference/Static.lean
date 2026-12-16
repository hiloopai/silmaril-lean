module

public import Silmaril.SSA.HeapInterference.Pool
public import Silmaril.SSA.Krishnaswami.Model.GhostHeap.Thms
public import Silmaril.SSA.Krishnaswami.Thread.DetCounterDiv.Thms

public section

namespace SSA.HeapInterference.Proofs

open Nom SepAlg Ref SSA.Std
open scoped ProdAlg Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem fixed_refill (l : 𝔸) (p : Option ℕ) (n : ℕ) {h g w w' : Heap 𝔸}
    (hp : h ∈ (family l p).sat .unit) (hj : Join h g w)
    (hj' : Join (Heap.single l (.num n)) g w') :
    (model 𝔸).Mt.out (giveUp l p (takeBack l (some n) (Tree.ret .unit))) w =
      (model 𝔸).Mt.out (Tree.ret PUnit.unit) w' := by
  have he : (model 𝔸).Mt.step (exhaleA .unit (family l p)) w = some {Res.mk ∅ (PUnit.unit, g)} :=
    Machine.withGhostT_step_exhale_of Heap.w1 (determinate l p) (join_comm hj) hp
  have hi : (model 𝔸).Mt.step (inhaleA .unit (family l (some n))) g =
      some {Res.mk ∅ (PUnit.unit, w')} := by
    rw [Machine.withGhostT_step_inhale]
    have hsub : ∀ k ∈ (family l (some n)).sat (), supp (𝔸 := 𝔸) k ⊆ supp (family l (some n)) := by
      rintro _ rfl
      exact supp_single_subset _ _
    rw [GhostHeap.inhaleSet_fix hsub]
    congr 1
    ext o
    constructor
    · rintro ⟨_, _, rfl, j, rfl⟩
      rw [join_func j (join_comm hj')]
      rfl
    · rintro rfl
      exact ⟨_, _, rfl, join_comm hj', rfl⟩
  exact (Machine.out_op_bind_uniq mt_equivariant mt_noInvent
    (fun π hπ _ => takeBack_support l (some n) (done_support l) π hπ) he).trans
    (Machine.out_op_bind_uniq mt_equivariant mt_noInvent (fun π hπ _ => done_support l π hπ) hi)

theorem fixed_readOnly (l : 𝔸) (n : ℕ) :
    (model 𝔸).Mt.Ro (giveUp l (some n) (takeBack l (some n) (Tree.ret .unit)))
      {Heap.single l (.num n)} := by
  rintro _ rfl g w j
  apply Machine.RoOut.congr (fixed_refill l (some n) n rfl j j).symm
  have h := Machine.outIs_ret (M := (model 𝔸).Mt) PUnit.unit w
  exact ⟨h.1, .inr ⟨.unit, (h.2.2 _).mpr rfl, h.2.1, fun o ho => (h.2.2 o).mp ho⟩⟩

theorem not_moving_readOnly (l : 𝔸) (n : ℕ) :
    ¬ (model 𝔸).Mt.psiRo PUnit {l}
      (giveUp l (some n) (takeBack l (some n) (Tree.ret .unit))) (Heap.single l (.num n)) := by
  intro ro
  have neg := not_refNom l (some n) (Heap.single l (.num n))
    (takeBack l (some n) (Tree.ret .unit))
  have hk := takeBack_support l (some n) (done_support l)
  have ra := ro.roAt
  simp only [Heap.supp_single, Val.supp_num, Finset.insert_empty, Finset.union_self] at ra
  rcases ra with h | ⟨x, h⟩
  · refine neg _ rfl hk ?_ (Machine.agreeNom_iff.mp h).1
    intro cov
    obtain ⟨_, _, _, _, r⟩ := Machine.aCovers_iff.mp cov
    obtain ⟨_, j⟩ := (r.bot_any (Tree.ret .unit) ⟨_, join_emp _⟩).2.2
    exact (of_join_single j).2.1 (mem_dom_single l _)
  · exact neg _ rfl hk (return_excludes l _ (mem_dom_single l _) _) (Machine.agreeNom_iff.mp h).1

theorem fixed_write_refill (l : 𝔸) (n : ℕ) :
    (model 𝔸).Mt.Agree (store l n) (giveUp l none (takeBack l (some n) (Tree.ret .unit)))
      ((family l none).sat .unit) := by
  rintro _ ⟨v, rfl⟩ g w j
  have hl := mem_dom_single l v
  have j' := Heap.join_set j (Finset.disjoint_left.mp (Heap.join_iff.mp j).1 hl) (.num n)
  rw [set_single] at j'
  rw [fixed_refill l none n ⟨v, rfl⟩ j j']
  have hs : (model 𝔸).Mt.step (writeA l (.num n)) w =
      some {Res.mk ∅ (PUnit.unit, w.set l (.num n))} := by
    exact (mt_step SEOp.write (l, .num n) w).trans
      ((Std.step_write l (.num n) w).trans (ite_eq_left (SSA.mem_dom_left j hl)))
  exact Machine.out_op_bind_uniq mt_equivariant mt_noInvent (fun π hπ _ => done_support l π hπ) hs

end SSA.HeapInterference.Proofs
