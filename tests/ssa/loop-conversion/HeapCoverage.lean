module

import Silmaril.SSA.LoopConversion.HeapCoverage.Thms

/-!
# Forget a different pointer on each backedge

On Neel Krishnaswami's standard heap, allocate a cell pointing to
the current location, free that location and jump with the new address.
Moving an overwrite across these rounds loses an old name repeatedly.
-/

namespace SSA.Designated.SC.Std.PrivateStore
open Designated.Ref SSA.Std LoopConversion Nom SepAlg
open scoped ProdAlg
noncomputable section

local instance : SepAlg (Tok ℕ (thr ℕ).Fml) := (inferInstance : NomSepAlg ℕ (Tok ℕ (thr ℕ).Fml)).toSepAlg

private abbrev E := PoolOrders.SC.Std.poolEq ℕ

private def points : LTyR (thr ℕ).parts [] loc :=
  .arr _ ⟨fun γ => {q | ∃ x, q.1.1.val γ.2 = some (.name x)}, fun π γ q ⟨x, hv⟩ => by
    refine ⟨π x, ?_⟩
    change (π • q.1.1).val (π γ.2) = _
    simp [hv]⟩ Fx.none

private theorem own : HasCell points := fun _ _ _ ⟨_, h⟩ => Heap.mem_dom_of_eq_some h

-- On a singleton heap the old name is gone after the write.
private theorem lost (n : ℕ) : ¬ Retained points n := by
  intro keep
  let p : LPart ℕ (Heap ℕ) (thr ℕ).Fml := ((Heap.single 0 (.name 1), emp), Obs.none)
  have val : p.1.1.val 0 = some (.name 1) := single_val_self _ _
  have h := keep () 0 p ⟨1, val⟩ _ val
  dsimp only [p] at h
  rw [SSA.Std.set_single, supp_prod, Heap.supp_single, Val.supp_num, supp_emp, Val.supp_name] at h
  simp at h

private def renew : Label (A := ℕ) (.prod done loc) loc :=
  .lam (.op SEOpD16.alloc (.pop SPOp.ptr (.var .z))
    (.op SEOpD16.free (.var (.s .z)) (.app (.snd .stoup) (.var (.s .z)))))

private abbrev Code := (thr ℕ).Tr (Unit ⊕ ℕ)

private def release (x y : ℕ) : Code :=
  Tree.node ⟨.inl (.inl SEOpD16.free), x⟩ fun _ => Tree.ret (.inr y)

private theorem den (γ : (model ℕ).env []) (x : ℕ) :
    renew.den γ x = Tree.node ⟨.inl (.inl SEOpD16.alloc), Val.name x⟩ (release x) := by
  unfold renew
  simp only [Ref.CTm.den]
  lg_simp
  simp only [Interpretation.val]
  change Tree.bind (Tree.thrF (Tree.op (allocA (.name x)))) (fun y =>
    Tree.bind (Tree.thrF (Tree.op (freeA x))) (fun _ => (Tree.ret (.inr y) : Code))) = _
  rw [Tree.op, Tree.thrF_node, Tree.bind_node]
  congr 1
  funext y
  erw [Tree.thrF_ret, Tree.ret_bind, Tree.op, Tree.thrF_node, Tree.bind_node]
  unfold release
  congr 1
  funext u
  erw [Tree.thrF_ret, Tree.ret_bind]

private theorem renew_total (j : ℕ) : CValidLabT (.prod output points) renew (holds j) := by
  intro γ x p h D hn hp m O ha
  have old : x ∈ p.1.1.dom := Heap.mem_dom_of_eq_some h
  have known := ((renew.funSupports_den γ).apply x).mono (Finset.coe_subset.mpr hn)
  rw [den] at known ⊢
  apply Machine.safeDTot_baseRev known
  intro g w join
  refine ⟨?_, fun _ => Store.bridge.i0 _ _, ?_⟩
  · erw [mt_step (𝔸 := ℕ) SEOpD16.alloc (.name x) w, step_allocD16]; exact Option.some_ne_none _
  rintro B y v ⟨s, st, hb, hB, hW⟩ _
  have hA : Disjoint B (supp (allocA (.name x))) := by
    rw [supp_allocA, Val.supp_name]
    exact hW.mono_right (Finset.singleton_subset_iff.mpr (w.dom_subset_supp (mem_dom_left join old)))
  have alloc : (model ℕ).Mt.Step (Tree.op (allocA (.name x))) w B (Tree.ret y) v :=
    Machine.step_op_iff.mpr ⟨s, y, st, hb, hB, hA, hW, rfl⟩
  obtain ⟨_, fresh, diff, rfl⟩ := step_alloc_iff.mp alloc
  change ℕ at x y
  have ne : y ≠ x := by simpa [Val.supp_name] using diff
  have outside : y ∉ g.dom := fun mem =>
    fresh (w.dom_subset_supp (mem_dom_left (join_comm join) mem))
  refine ⟨_, Heap.join_set join outside _, ?_⟩
  have more := Tree.supports_node_sub known y
  unfold release at more ⊢
  apply Machine.safeDTot_baseRev (more.mono (Finset.coe_subset.mpr (by
    erw [supp_prod]
    exact Finset.union_subset_union Finset.subset_union_left Finset.subset_union_left)))
  intro g' w' join'
  have del : x ∈ (p.1.1.set y (.name x)).dom := by simp [old]
  refine ⟨?_, fun _ => Store.bridge.i0 _ _, ?_⟩
  · erw [mt_step (𝔸 := ℕ) SEOpD16.free x w', step_freeD16, ite_eq_left (mem_dom_left join' del)]
    exact Option.some_ne_none _
  rintro B' u v' ⟨s', st', hb', hB', hW'⟩ _
  have hA' : Disjoint B' (supp (freeA x)) :=
    hW'.mono_right (supp_freeA_subset (w'.dom_subset_supp (mem_dom_left join' del)))
  have free : (model ℕ).Mt.Step (Tree.op (freeA x)) w' B' (Tree.ret u) v' :=
    Machine.step_op_iff.mpr ⟨s', u, st', hb', hB', hA', hW', rfl⟩
  obtain ⟨_, _, rfl⟩ := step_free_iff.mp free
  refine ⟨_, Heap.join_erase join' del, Machine.safeDTot_retRev ?_ ⟨?_, fun _ => rfl⟩⟩
  · apply Machine.supports_ret_inr.mpr
    apply SSA.Ref.supports_ret_of
    erw [supp_prod y]
    exact ((Finset.subset_union_left.trans Finset.subset_union_right).trans
      Finset.subset_union_left).trans Finset.subset_union_left
  · refine ⟨x, ?_⟩
    simp [Heap.erase_val, Heap.set_val, ne]

-- The original writes a different number and restores the cell before allocation.
-- Equality of the square therefore uses a semantic equation on the owned cell.
private def original (j : ℕ) : Label (A := ℕ) (.prod done loc) loc :=
  .slet (.slet renew ((put (j + 1)).ssubst (put j))) (put j)

private def converted (j : ℕ) : Label (A := ℕ) (.prod done loc) loc :=
  .slet (Labels.edge (put j)) renew

private theorem idEq {m} (J : LTyR (thr ℕ).parts [] m) : CEqLab (ξ := Comp.all9BA []) E J .stoup .stoup J :=
  CEqLab.refl equivariantD16 Heap.w1 (SafeRel.ValidLab.stoup (R := scPart (thr ℕ)) scPart_ret J)

example (j : ℕ) :
    ¬ Retained points j ∧ CEqLab E output (.fix .stoup (original j))
      ((put j).ssubst (.fix .stoup (converted j))) points := by
  have store := CEqLab.refl (E := E) equivariantD16 Heap.w1 (put_owned j own).forget
  have step := CEqLab.refl (E := E) equivariantD16 Heap.w1 (renew_total j).forget
  have i := idEq (.prod output (holds j))
  have back : CEqLab E (.prod output (holds j)) (Labels.edge (put j)) (Labels.edge (put j)) (.prod output points) := by
    apply i.fst.pair
    intro γ x p mem D hx hp
    rw [← CTm.den_slet_beta]
    exact (i.snd.slet store) γ x p mem D hx hp
  have resets : CEqLab E (.prod output points) (.slet renew ((put (j + 1)).ssubst (put j))) renew (holds j) := by
    intro γ x p mem D hx hp
    have c := (step.slet (undo j (j + 1))) γ x p mem D hx hp
    change RelAt E _ _ _ _ _ _ at c
    rw [CTm.den_stoup_slet] at c
    exact c
  have t := resets.slet store
  have u := back.slet step
  have sq : UniformDer.Square E output points (holds j) (original j) (converted j) (put j) := by
    intro γ x p mem D hx hp
    have comp := (back.slet t) γ x p mem D hx hp
    change RelAt E _ _ _ _ _ _ at comp ⊢
    unfold original converted
    rw [← CTm.den_slet_beta, ← CTm.den_slet_beta]
    rw [CTm.den_slet_assoc (Labels.edge (put j)) renew] at comp
    exact comp
  exact ⟨lost j, HeapCoverage.overwrite j own (idEq output).left t.left u.left sq ⟨⟨trivial, trivial⟩, trivial⟩⟩

end
end SSA.Designated.SC.Std.PrivateStore
