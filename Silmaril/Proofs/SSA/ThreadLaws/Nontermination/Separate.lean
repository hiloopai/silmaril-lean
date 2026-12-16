module

public import Silmaril.Proofs.SSA.ThreadLaws.Nontermination.Observer
public import Silmaril.Proofs.SSA.ThreadLaws.Nontermination.Typing
public import Silmaril.SSA.OuterSoundness.Thms

/-! Transport the observed distinction through the applicable fork equations
in Neel Krishnaswami's *SSA v2* §§4.12–4.13. -/

public section

namespace Silmaril.Proofs.SSA.ThreadLaws.Nontermination

open _root_.SSA Nom Ref SepAlg Std
open Silmaril.SSA.ThreadLaws.Commute Silmaril.SSA.ThreadLaws.Nontermination
open scoped ProdAlg

noncomputable section

local instance : SepAlg Share := (inferInstance : NomSepAlg ℤ Share).toSepAlg

theorem input : (full, Obs.none) ∈ owns.assn.sat arg := by
  refine ⟨⟨Val.num 0, ?_⟩, rfl⟩
  change full = statePart (Heap.single ((model ℤ).val (.var .z) arg) (.num 0))
  erw [Std.val_var_z]
  rfl

theorem valid {r : CTm T Γ (.arr .unit) .reg}
    (h : r ∈ forms empty spin free ∨ r ∈ forms owns free spin) : CValidReg L r owns.assn := by
  obtain ⟨_, ht⟩ := typed h
  exact (OuterSoundness.standard ht).1

theorem free_total : CValidRegT L free owns.assn :=
  (OuterSoundness.standard free_der).1

theorem spin_partial : CValidReg L spin empty.assn :=
  (OuterSoundness.standard spin_der).1

theorem spin_not_total {K : LTyR T.parts Γ (.arr .unit)} {P : CAssn T Γ}
    (hp : (P.sat arg).Nonempty) : ¬ CValidRegT K spin P := by
  rintro h
  obtain ⟨q, hq⟩ := hp
  have ht := h.not_diverges_cut equivariant noInvent Heap.w1 hq
    (D := supp arg ∪ supp q.1) Finset.subset_union_left Finset.subset_union_right
  rw [spin_den, Tree.cut_bot] at ht
  exact ht M.diverges_bot

private theorem distinct : ¬ Pool.ShowsLe M T.sem known freed ⊥ full := by
  intro h
  obtain ⟨D, σ, hr, _⟩ := h.divAt observer known emp 0 _ none (Finset.Subset.refl _)
    start (fun _ => rfl) ⟨_, Pool.fitsAt_closed (join_emp full)⟩ full reached
  exact blocked ⟨D, σ, hr⟩

theorem not_commute_child :
    ¬ PoolEqAt (left spin free done) (right spin free done) owns.assn := by
  intro h
  have hs := (h arg _ input known arg_known full_known).2
  rw [spin_left, free_right] at hs
  exact distinct hs

theorem not_commute_parent :
    ¬ PoolEqAt (left free spin done) (right free spin done) owns.assn := by
  intro h
  have hs := (h arg _ input known arg_known full_known).1
  rw [free_left, spin_right] at hs
  exact distinct hs

private theorem done_valid : CValidReg L.wk done (empty.wk.assn.star empty.wk.assn) :=
  (OuterSoundness.standard done_der).1

theorem past_spin : CEqReg (poolEq ℤ) L (early empty empty spin free done)
    (late empty empty spin free done) owns.assn := by
  have he := past (L := L) (P := empty) (Q := empty) equivariant noInvent Heap.w1 localAct
    (fun _ => precise _) spin_partial free_total done_valid trivial
  rwa [empty_assn, emp_star] at he

theorem finish_spin : CEqReg (poolEq ℤ) L (late empty empty spin free done)
    (right spin free done) owns.assn := by
  have he := finish (L := L) (P := empty) (Q := empty) equivariant noInvent Heap.w1 localAct
    (fun _ => precise _) spin_partial free_total.forget done_valid
  rwa [empty_assn, emp_star] at he

theorem first_free : CEqReg (poolEq ℤ) L (early owns empty free spin done)
    (left free spin done) owns.assn := by
  have he := first (L := L) (P := owns) (Q := empty) equivariant noInvent Heap.w1 localAct
    (fun _ => precise _) free_total spin_partial done_valid trivial
  rwa [empty_assn, star_emp] at he

theorem finish_free : CEqReg (poolEq ℤ) L (late owns empty free spin done)
    (right free spin done) owns.assn := by
  have he := finish (L := L) (P := owns) (Q := empty) equivariant noInvent Heap.w1 localAct
    (fun _ => precise _) free_total.forget spin_partial done_valid
  rwa [empty_assn, star_emp] at he

theorem not_forkFirst :
    ¬ PoolEqAt (early empty empty spin free done) (left spin free done) owns.assn := by
  intro h
  have he := (ceqReg_pool_iff equivariant noInvent Heap.w1 localAct).2
    ⟨past_spin.left, valid (.inl (List.mem_cons_self ..)), h⟩
  exact not_commute_child ((ceqReg_pool_iff equivariant noInvent Heap.w1 localAct).1
    (he.symm.trans (past_spin.trans finish_spin))).2.2

theorem not_forkPast :
    ¬ PoolEqAt (early owns empty free spin done) (late owns empty free spin done) owns.assn := by
  intro h
  have he := (ceqReg_pool_iff equivariant noInvent Heap.w1 localAct).2
    ⟨first_free.left, finish_free.left, h⟩
  exact not_commute_parent ((ceqReg_pool_iff equivariant noInvent Heap.w1 localAct).1
    (first_free.symm.trans (he.trans finish_free))).2.2

end

end Silmaril.Proofs.SSA.ThreadLaws.Nontermination
