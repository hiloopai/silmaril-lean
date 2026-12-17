module

import Silmaril.SSA.LoopConversion.SilentTransfer.Thms
import Silmaril.SSA.LoopConversion.Reset.Thms
import Silmaril.SSA.Refinement.UniformReserve.Fork.Thms

/-!
# Overwrite a pointer and forget a fresh joined ID on feedback

Independent client for Neel Krishnaswami's standard SC heap. Both rounds
fork a child. The original round has two extra writes before each fork.
-/

namespace SSA.Designated.SC.Std.PrivateStore

open Designated.Ref SSA.Std LoopConversion Nom SepAlg
open scoped ProdAlg
noncomputable section

local instance : SepAlg (Tok ℕ (thr ℕ).Fml) := (inferInstance : NomSepAlg ℕ (Tok ℕ (thr ℕ).Fml)).toSepAlg
local instance : SepAlg (Part ℕ (Heap ℕ) (thr ℕ).Fml) :=
  (inferInstance : NomSepAlg ℕ (Part ℕ (Heap ℕ) (thr ℕ).Fml)).toSepAlg

private abbrev E := PoolOrders.SC.Std.poolEq ℕ
private abbrev key : sigD16.LTy := .arr (.prod (.base .loc) (.base .tid))

-- The first component is an owned address. The second can be discarded.
private def old : LTyR (thr ℕ).parts [] key :=
  .arr _ ⟨fun γ => {q | γ.2.1 ∈ q.1.1.dom}, fun _ _ _ h => smul_mem_dom.mpr h⟩ Fx.none

private def cell : LTyR (thr ℕ).parts [] loc :=
  .arr _ ⟨fun γ => {q | γ.2 ∈ q.1.1.dom}, fun _ _ _ h => smul_mem_dom.mpr h⟩ Fx.none

private theorem own : HasCell cell := fun _ _ _ h => h

private def changeKey : Label (A := ℕ) loc key :=
  .slet (put 0) (.lam (.app .stoup (.letpair (.var .z) (.var (.s .z)))))

private theorem convert (γ : (model ℕ).env []) (x : ℕ × ℕ) :
    changeKey.den γ x = (put 0).den γ x.1 := by
  simp only [changeKey, Ref.CTm.den, Tm.lg, Tm.ren, Ref.Interpretation.val, Tree.ret_bind]
  rfl

private theorem convert_base (γ : (model ℕ).env []) (x : ℕ × ℕ) :
    Labels.base changeKey γ x = Store.write x.1 (.num 0) x.1 := by
  rw [Labels.base, convert, ← Labels.base, put_base]

private theorem ok : CValidLabT (holds 0) changeKey old := by
  intro γ x p mem D hs hp
  rw [convert]
  exact put_owned 0 own γ x.1 p mem D
    (Finset.union_subset (Finset.subset_union_left.trans hs) (by
      rw [supp_prod x.1 x.2] at hs
      exact Finset.subset_union_left.trans (Finset.subset_union_right.trans hs))) hp

private theorem ph : Labels.Private changeKey := by
  refine ⟨⟨(put_private 0).1, trivial⟩, fun γ x => ?_⟩
  rw [convert_base, ← put_base 0 γ]
  exact (put_private 0).2 γ _

private theorem one : Labels.Single old changeKey := by
  rintro γ x w ⟨τ, o, mem⟩
  rw [convert_base]
  exact Store.write_one mem

-- Cell 0 points to 1 and the old ID is 2. Both disappear.
private theorem lost : ¬ SilentTransfer.Retains old changeKey := by
  intro keep
  let p : LPart ℕ (Heap ℕ) (thr ℕ).Fml := ((Heap.single 0 (.name 1), emp), Obs.none)
  have mem : p ∈ old.at () (0, 2) := by change 0 ∈ p.1.1.dom; simp [p]
  have ret : (model ℕ).Mt.Exits (Labels.base changeKey () (0, 2)) p.1.1 ∅ 0 (p.1.1.set 0 (.num 0)) := by
    rw [convert_base, Store.write_exit mem]
    exact ⟨rfl, rfl⟩
  have le := keep () (0, 2) p mem 0 _ ret
  dsimp only [p] at le
  rw [SSA.Std.set_single, supp_prod, supp_prod, Heap.supp_single, Heap.supp_single, Val.supp_num, Val.supp_name,
    supp_emp (L := Tok ℕ (thr ℕ).Fml)] at le
  have no : supp (𝔸 := ℕ) (() : (model ℕ).env []) = ∅ :=
    Finset.subset_empty.mp (supp_subset fun _ _ => rfl)
  rw [no] at le
  have bad := le (show 1 ∈ _ by simp)
  simp [Nom.supp_name] at bad

private def renew : Label (A := ℕ) (.prod done key) loc :=
  .lam (UniformReserve.forkThen (.app (.snd .stoup) (.pair (.var (.s .z)) (.var .z))))

open Pool Pool.UniformSwap Machine

private abbrev Code := (thr ℕ).Tr (Unit ⊕ (ℕ × ℕ))

private def waitFor (x i : ℕ) : Code :=
  Tree.node ⟨.inr .join, i⟩ fun _ => Tree.ret (.inr (x, i))

private abbrev f (x : ℕ) := (UniformReserve.nothing (Γ := [.base .loc])).at ((), x)

private theorem den (x : ℕ) :
    renew.den () x = Tree.node (⟨.inr .fork, (f x, f x)⟩ : (thrSigF ℕ (thr ℕ).Fml (model ℕ).sig).Act)
      (Sum.elim (waitFor x) fun _ => Tree.stopT) := by
  let back : CTm (thr ℕ) [.base .tid, .base .loc]
      (Comp.all9BA ([.base .tid, .base .loc] : Ctx sigD16)) (.prod done key) .reg :=
    .app (.snd .stoup) (.pair (.var (.s .z)) (.var .z))
  change (UniformReserve.forkThen back).den ((), x) = _
  unfold UniformReserve.forkThen
  erw [Ref.CTm.den_fork]
  refine congrArg _ (funext ?_)
  rintro (i | _)
  · change (CTm.join (.var .z) back).den (((), x), (thr ℕ).tidN.of i) = waitFor x i
    erw [Ref.CTm.den_join]
    have idVal : (model ℕ).val (Tm.lg (c := Comp.all9BA ([.base .tid, .base .loc] : Ctx sigD16)) (.var .z))
        (((), x), (thr ℕ).tidN.of i) = i := by
      simp only [Tm.lg, Tm.ren, Ref.Interpretation.val]
      rfl
    have ret : back.den (((), x), (thr ℕ).tidN.of i) = (Tree.ret (.inr (x, i)) : Code) := by
      simp only [back, Ref.CTm.den, Tm.lg, Tm.ren, Ref.Interpretation.val]
      rfl
    erw [idVal, ret]
    rfl
  exact Tree.ret_bind _ _

private theorem joined (x : ℕ) : Joined ∅ (renew.den () x) := by
  rw [den]
  refine joined_node.mpr ⟨fun _ => rfl, ?_⟩
  rintro (i | _)
  · refine joined_node.mpr ⟨(fun h => by cases h), ?_⟩
    intro _
    change Joined ((insert i ∅ : Finset ℕ).erase i) (Tree.ret (.inr (x, i)) : Code)
    rw [Finset.erase_insert (Finset.notMem_empty i)]
    exact joined_ret _
  change Joined ∅ Tree.stopT
  rw [Tree.stopT_eq]
  exact joined_node.mpr ⟨fun _ => rfl, fun e => e.elim⟩

private theorem validity : CValidLab (.prod output old) renew (holds 0) := by
  rintro ⟨⟩ x p mem D hx hp
  have hs := ((renew.funSupports_den ()).apply x).mono (Finset.coe_subset.mpr hx)
  rw [den] at hs ⊢
  have unit : emp ∈ (thr ℕ).sem (f x) := rfl
  apply safeD_forkRev hs (thr_precise _) unit (join_comm (join_emp _))
  intro i _
  constructor
  · change (model ℕ).Mt.SafeDRev _ _ _ _ (Tree.stopT : Code) _
    rw [Tree.stopT_eq]
    exact safeD_stopRev (fun π _ => by rw [← Tree.stopT_eq, Tree.smul_stopT]) unit
  intro pp j
  have wh : Supports (↑(insert i D) : Set ℕ) (waitFor x i) := by
    have h := Tree.supports_node_sub hs (Sum.inl i)
    erw [supp_inl, Nom.supp_name] at h
    simpa using h
  apply safeD_joinRev wh j
  rintro u rfl v jv
  rw [← join_func (join_emp p.1) jv]
  apply safeD_retRev
  · refine supports_ret_inr.mpr (SSA.Ref.supports_ret_of ?_)
    rw [supp_prod, Nom.supp_name i]
    exact (Finset.union_subset ((Finset.subset_union_right.trans hx).trans (Finset.subset_insert _ _))
      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self ..))).trans Finset.subset_union_left
  exact ⟨∅, Heap.mem_dom_of_eq_some mem⟩

private def original : Label (A := ℕ) (.prod done key) key :=
  .slet (.slet renew ((put 1).ssubst (put 0))) changeKey

private def converted : Label (A := ℕ) (.prod done loc) loc :=
  .slet (Labels.edge changeKey) renew

example : ¬ changeKey.Pure ∧ ¬ original.Local ∧ ¬ converted.Local :=
  ⟨by
    intro pure
    obtain ⟨_, eq, _⟩ := pure.exists_map ()
    have bad := eq (0, 1)
    rw [convert, put_den, Store.write, Tree.thrF_node] at bad
    exact Tree.ret_ne_node _ _ _ bad.symm, fun loc => loc.1.1, fun loc => loc.2⟩

private theorem allJoined (γ : (model ℕ).env []) (x : (model ℕ).lab key) : Joined ∅ (original.den γ x) := by
  cases γ
  apply joined_bind (SilentTransfer.joined_of_local ph.1 () x)
  intro y
  apply joined_bind _ joined
  rw [CTm.den_ssubst_lab]
  exact joined_bind (SilentTransfer.joined_of_local (put_private 1).1 () y)
    (SilentTransfer.joined_of_local (put_private 0).1 ())

private theorem idEq {m} (J : LTyR (thr ℕ).parts [] m) :
    CEqLab (ξ := Comp.all9BA []) E J .stoup .stoup J :=
  CEqLab.refl equivariantD16 Heap.w1 (SafeRel.ValidLab.stoup (R := scPart (thr ℕ)) scPart_ret J)

-- Rewriting the restoring pair of writes needs the semantic law at the
-- owned cell. The two bodies have different actions and parameter types.
example : ¬ SilentTransfer.Retains old changeKey ∧
    CEqLab E output (.fix .stoup original) (changeKey.ssubst (.fix .stoup converted)) old := by
  have store := CEqLab.refl (E := E) equivariantD16 Heap.w1 ok.forget
  have step := CEqLab.refl (E := E) equivariantD16 Heap.w1 validity
  have i := idEq (.prod output (holds 0))
  have back : CEqLab E (.prod output (holds 0)) (Labels.edge changeKey) (Labels.edge changeKey)
      (.prod output old) := by
    apply i.fst.pair
    intro γ x p mem D hx hp
    rw [← CTm.den_slet_beta]
    exact (i.snd.slet store) γ x p mem D hx hp
  have reset : CEqLab E (.prod output old) (.slet renew ((put 1).ssubst (put 0))) renew (holds 0) := by
    intro γ x p mem D hx hp
    have c := (step.slet (undo 0 1)) γ x p mem D hx hp
    change RelAt E _ _ _ _ _ _ at c
    rw [CTm.den_stoup_slet] at c
    exact c
  have a := reset.slet store
  have b := back.slet step
  have sq : UniformDer.Square E output old (holds 0) original converted changeKey := by
    intro γ x p mem D hx hp
    have cmp := (back.slet a) γ x p mem D hx hp
    change RelAt E _ _ _ _ _ _ at cmp ⊢
    unfold original converted
    rw [← CTm.den_slet_beta, ← CTm.den_slet_beta]
    rw [CTm.den_slet_assoc (Labels.edge changeKey) renew] at cmp
    exact cmp
  exact ⟨lost, SilentTransfer.simulation (idEq output).left a.left b.left ok.forget ph
    (SilentTransfer.terminates_of_total ph ok) sq (.inr ⟨one, .inr (.inr allJoined)⟩)⟩

end
end SSA.Designated.SC.Std.PrivateStore
