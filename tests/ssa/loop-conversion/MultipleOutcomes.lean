module

import Silmaril.SSA.LoopConversion.SilentTransfer.Multiple.Thms
import Silmaril.SSA.LoopConversion.Alternatives.Thms
import Silmaril.SSA.LoopConversion.Reset.Thms
import Silmaril.SSA.Refinement.UniformReserve.Fork.Thms

/-!
# Two returns and two heaps after a fork and join

Independent client of Neel Krishnaswami's standard SC semantics. Extends
the joined-child construction in `SilentTransfer.lean` with the designated flip.
-/

namespace SSA.Designated.SC.Std.PrivateStore.MultipleExample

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

private abbrev tagged : sigD16.LTy := .prod loc loc
private abbrev target : LTyR (thr ℕ).parts [] tagged := .prod (holds 0) (holds 1)

private def store (n : ℕ) : Label (A := ℕ) loc key :=
  .slet (put n) (.lam (.app .stoup (.letpair (.var .z) (.var (.s .z)))))

private theorem store_den (n : ℕ) (γ : (model ℕ).env []) (x : ℕ × ℕ) :
    (store n).den γ x = (put n).den γ x.1 := by
  simp only [store, Ref.CTm.den, Tm.lg, Tm.ren, Ref.Interpretation.val, Tree.ret_bind]
  rfl

private theorem store_ok (n : ℕ) : CValidLabT (holds n) (store n) old := by
  intro γ x p mem D hs hp
  rw [store_den]
  exact put_owned n own γ x.1 p mem D
    (Finset.union_subset (Finset.subset_union_left.trans hs) (by
      rw [supp_prod x.1 x.2] at hs
      exact Finset.subset_union_left.trans (Finset.subset_union_right.trans hs))) hp

private def branch (b : Bool) : Label (A := ℕ) tagged key :=
  .slet (if b then .snd .stoup else .fst .stoup) (store b.toNat)

private def result (b : Bool) (x : ℕ) : ℕ ⊕ ℕ := if b then .inr x else .inl x

private theorem branch_base (b : Bool) (γ : (model ℕ).env []) (x : ℕ × ℕ) :
    Labels.base (branch b) γ x = Store.write x.1 (.num b.toNat) (result b x.1) := by
  unfold branch Labels.base
  change Tree.exits (Tree.bind ((store b.toNat).den γ x) _) = _
  rw [store_den, put_den, Store.write, writeA,
    Tree.thrF_node_mk (S := (model ℕ).sig) (.inl SEOpD16.write) (x.1, .num b.toNat), Tree.bind_node]
  erw [Tree.exits_node (S := (model ℕ).sig) (.inl SEOpD16.write) (x.1, .num b.toNat)]
  congr 1
  funext y
  erw [Tree.thrF_ret, Tree.ret_bind]
  cases b <;> exact Tree.exits_ret _

private theorem branch_ok (b : Bool) : CValidLabT target (branch b) old := by
  have tags : (scTot (thr ℕ)).ValidLab (ξ := Comp.all9BA []) target .stoup target :=
    SafeRel.ValidLab.stoup (R := scTot (thr ℕ)) scTot_ret target
  cases b
  · exact SafeRel.ValidLab.slet (scTot_seq equivariantD16 Heap.w1) tags.fst (store_ok 0)
  exact SafeRel.ValidLab.slet (scTot_seq equivariantD16 Heap.w1) tags.snd (store_ok 1)

private theorem branch_private (b : Bool) : Labels.Private (branch b) := by
  constructor
  · cases b <;> exact ⟨trivial, (put_private _).1, trivial⟩
  intro γ x
  rw [branch_base, Store.write]
  exact Machine.Acts.node_intro (Store.write_stable _ _) (fun _ => .ret _ _)

private def change : Label (A := ℕ) tagged key := Labels.choose (branch false) (branch true)
private theorem ok : CValidLabT target change old := Labels.choose_total (branch_ok false) (branch_ok true)
private theorem priv : Labels.Private change := Labels.choose_private (branch_private false) (branch_private true)

private abbrev initial : Heap ℕ := Heap.single 0 (.name 1)
private abbrev part : LPart ℕ (Heap ℕ) (thr ℕ).Fml := ((initial, emp), Obs.none)
private theorem admitted : part ∈ old.at () (0, 2) := by change 0 ∈ initial.dom; simp [initial]

theorem twoExits (b : Bool) :
    (model ℕ).Mt.Exits (Labels.base change () (0, 2)) initial ∅ (result b 0) (Heap.single 0 (.num b.toNat)) := by
  have pick : (model ℕ).Mt.Exits (Labels.base (branch b) () (0, 2)) initial ∅
      (result b 0) (Heap.single 0 (.num b.toNat)) := by
    rw [branch_base, Store.write_exit (show 0 ∈ initial.dom from admitted), SSA.Std.set_single]
    exact ⟨rfl, rfl⟩
  apply (Labels.choose_exits ..).mpr
  cases b
  · exact .inl pick
  exact .inr pick

theorem different : result false 0 ≠ result true 0 ∧
    Heap.single 0 (.num 0) ≠ (Heap.single 0 (.num 1) : Heap ℕ) := by
  refine ⟨(fun h => by cases h), fun h => ?_⟩
  have e := congrArg (fun v : Heap ℕ => v.val 0) h
  simp [single_val_self] at e

theorem notSingle : ¬ Labels.Single old change := by
  intro h
  have one := h () (0, 2) initial ⟨_, _, admitted⟩
  exact different.1 (Prod.mk.inj (Res.eq_of_mk_eq_mk_empty (one.exits_eq (twoExits false) (twoExits true))).1).1

theorem erasesPointer : ¬ SilentTransfer.Retains old change := by
  intro keep
  have le := keep () (0, 2) part admitted _ _ (twoExits false)
  change supp (𝔸 := ℕ) ((0, 2) : ℕ × ℕ) ∪ supp (Heap.single 0 (.name 1) : Heap ℕ) ⊆
    supp (() : (model ℕ).env []) ∪ supp (.inl 0 : ℕ ⊕ ℕ) ∪ supp (Heap.single 0 (.num 0), part.1.2) at le
  rw [supp_prod, supp_prod, supp_inl, Heap.supp_single, Heap.supp_single, Val.supp_num, Val.supp_name,
    supp_emp (L := Tok ℕ (thr ℕ).Fml)] at le
  have no : supp (𝔸 := ℕ) (() : (model ℕ).env []) = ∅ :=
    Finset.subset_empty.mp (supp_subset fun _ _ => rfl)
  rw [no] at le
  have bad := le (show 1 ∈ _ by simp)
  simp [Nom.supp_name] at bad

theorem notPure : ¬ change.Pure := by
  intro pure
  obtain ⟨_, eq, _⟩ := pure.exists_map ()
  have bad := eq (0, 2)
  rw [change, Labels.choose_den, Tree.op, Tree.thrF_node, Tree.bind_node] at bad
  exact Tree.ret_ne_node _ _ _ bad.symm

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

private theorem validity (n : ℕ) : CValidLab (.prod output old) renew (holds n) := by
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

private def reset (n : ℕ) : Label (A := ℕ) (.prod done key) loc :=
  .slet renew ((put 2).ssubst (put n))

private def original : Label (A := ℕ) (.prod done key) key :=
  .slet (.pair (reset 0) (reset 1)) change

private def converted : Label (A := ℕ) (.prod done tagged) tagged :=
  .slet (Labels.edge change) (.pair renew renew)

theorem threaded : ¬ original.Local ∧ ¬ converted.Local :=
  ⟨fun loc => loc.1.1.1, fun loc => loc.2.1⟩

private theorem joinedReset (n x : ℕ) : Joined ∅ ((reset n).den () x) := by
  apply joined_bind _ joined
  rw [CTm.den_ssubst_lab]
  exact joined_bind (SilentTransfer.joined_of_local (put_private 2).1 () x)
    (SilentTransfer.joined_of_local (put_private n).1 ())

theorem allJoined (γ : (model ℕ).env []) (x : (model ℕ).lab key) : Joined ∅ (original.den γ x) := by
  cases γ
  apply joined_bind (SilentTransfer.joined_of_local priv.1 () x)
  rintro (y | y)
  · exact joinedReset 0 y
  exact joinedReset 1 y

private theorem idEq {m} (J : LTyR (thr ℕ).parts [] m) :
    CEqLab (ξ := Comp.all9BA []) E J .stoup .stoup J :=
  CEqLab.refl equivariantD16 Heap.w1 (SafeRel.ValidLab.stoup (R := scPart (thr ℕ)) scPart_ret J)

private theorem resetEq (n : ℕ) : CEqLab E (.prod output old) (reset n) renew (holds n) := by
  intro γ x p mem D hx hp
  have step := CEqLab.refl (E := E) equivariantD16 Heap.w1 (validity n)
  have cmp := (step.slet (undo n 2)) γ x p mem D hx hp
  change RelAt E _ _ _ _ _ _ at cmp
  rw [CTm.den_stoup_slet] at cmp
  exact cmp

theorem roundSquare : CValidLab (.prod output old) original old ∧
    CValidLab (.prod output target) converted target ∧
    UniformDer.Square E output old target original converted change := by
  have store := CEqLab.refl (E := E) equivariantD16 Heap.w1 ok.forget
  have i := idEq (.prod output target)
  have back : CEqLab E (.prod output target) (Labels.edge change) (Labels.edge change)
      (.prod output old) := by
    apply i.fst.pair
    intro γ x p mem D hx hp
    rw [← CTm.den_slet_beta]
    exact (i.snd.slet store) γ x p mem D hx hp
  have step := (resetEq 0).pair (resetEq 1)
  have a := step.slet store
  refine ⟨a.left, (back.slet step).symm.left, ?_⟩
  intro γ x p mem D hx hp
  have cmp := (back.slet a) γ x p mem D hx hp
  change RelAt E _ _ _ _ _ _ at cmp ⊢
  unfold original converted
  rw [← CTm.den_slet_beta, ← CTm.den_slet_beta]
  rw [CTm.den_slet_assoc (Labels.edge change) (.pair renew renew)] at cmp
  exact cmp

theorem equation : CEqLab E output (.fix .stoup original) (change.ssubst (.fix .stoup converted)) old :=
  SilentTransfer.simulation_of_joined (idEq output).left roundSquare.1 roundSquare.2.1 ok.forget
    priv (SilentTransfer.terminates_of_total priv ok) roundSquare.2.2 allJoined

-- Direct public client of the local-first lemma with the designated branching theorem.
theorem schedule {Y : Type} [Nominal ℕ Y] {V : Pool.Env ℕ (Heap ℕ) (thr ℕ).Fml Y}
    [MulAction (FinPerm ℕ) V.Q] {q : V.Q} {D : Finset ℕ}
    {σ : Pool.Cfg ℕ (model ℕ).sig (Heap ℕ) (thr ℕ).Fml Y}
    {p : Part ℕ (Heap ℕ) (thr ℕ).Fml} {t : ℕ} {i : (model ℕ).sig.Kind} {v : (model ℕ).sig.Arg i}
    {f : (model ℕ).sig.Ret i → (thr ℕ).Tr Y}
    (loc : (model ℕ).Mt.LocalAct ⟨i, v⟩) (kn : Known V D σ q)
    (gd : GoodRev (model ℕ).Mt (thr ℕ).sem D σ (V.part q))
    (atRoot : σ.pool.val t = some (Tree.node ⟨.inl i, v⟩ f, p))
    (k : Sys.MarkRank.Test) (pass : Sys.MarkRank.Pass (sys (model ℕ).Mt (thr ℕ).sem V) k (D, σ, q)) :
    ∃ w, SStep (model ℕ).Mt (thr ℕ).sem V t (D, σ, q) w ∧
      Sys.MarkRank.Pass (sys (model ℕ).Mt (thr ℕ).sem V) k w :=
  Pool.UniformSwap.advance_test Heap.w1 (Model.mt_persAct localActD16 Heap.w1) mt_equivariant mt_noInvent
    (thr ℕ).sem_smul loc (finiteBranching Y) (fun _ _ _ => Store.bridge.i0 _ _) kn gd atRoot k pass

private abbrev watch := Pool.Env.still (ℕ ⊕ ℕ) (emp : Part ℕ (Heap ℕ) (thr ℕ).Fml)
private abbrev names := insert 3 (supp (() : (model ℕ).env []) ∪ supp ((0, 2) : ℕ × ℕ) ∪ supp part.1 : Finset ℕ)
private abbrev initialPool := Cfg.one Tbl.nil 3 (change.den () (0, 2)) part.1 none

theorem initialized : Start watch names Tbl.nil 3 part.1 none .unit ∧
    Fits (thr ℕ).sem initialPool (watch.part .unit) := by
  exact ⟨start_still (by simp [supp_emp]) (Finset.mem_insert_self ..)
    (Finset.subset_union_right.trans (Finset.subset_insert _ _)), _, fitsAt_one (join_emp _)⟩

theorem poolPaths (b : Bool) : (sys (model ℕ).Mt (thr ℕ).sem watch).SReach
    (names, initialPool, .unit)
    (names, Cfg.one Tbl.nil 3 (Tree.ret (result b 0)) (Heap.single 0 (.num b.toNat), emp) none, .unit) := by
  obtain ⟨st, fit⟩ := initialized
  have v := ok.forget () (0, 2) part admitted names
    (Finset.subset_union_left.trans (Finset.subset_insert _ _)) st.part
  have safe := v.conseq (fun _ => Set.subset_univ _) (fun _ _ h => h)
  have root : initialPool.pool.val 3 = some (Tree.bind (change.den () (0, 2)) Tree.ret, part.1) := by
    rw [Tree.bind_ret]
    exact FMap.val_single_self ..
  have path := SilentTransfer.replay_private ok.forget priv (SilentTransfer.terminates_of_total priv ok)
    admitted (st.known safe.supports) (good_one_of_safeDRev safe subset_rfl (stopOk_empty _) fit) root (twoExits b)
  rw [Cfg.one_setThr'] at path
  exact path

end
end SSA.Designated.SC.Std.PrivateStore.MultipleExample
