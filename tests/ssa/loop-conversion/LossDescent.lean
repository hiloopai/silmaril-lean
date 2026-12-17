module

import Silmaril.SSA.LoopConversion.SilentTransfer.Descent.Thms
import Silmaril.SSA.LoopConversion.Reset.Thms
import Silmaril.SSA.Refinement.UniformReserve.Fork.Thms

/-!
# Forget an ID and overwrite a pointer after detaching the child

Independent client for Neel Krishnaswami's standard SC heap. Both rounds
can leave a child running on feedback. The original parent remembers
its fresh ID. The converted parent remembers the address alone.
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

private theorem ok : CValidLabT (holds 0) changeKey old := by
  intro γ x p mem D hs hp
  rw [convert]
  exact put_owned 0 own γ x.1 p mem D
    (Finset.union_subset (Finset.subset_union_left.trans hs) (by
      rw [supp_prod x.1 x.2] at hs
      exact Finset.subset_union_left.trans (Finset.subset_union_right.trans hs))) hp

private theorem idEq {m} (J : LTyR (thr ℕ).parts [] m) :
    CEqLab (ξ := Comp.all9BA []) E J .stoup .stoup J :=
  CEqLab.refl equivariantD16 Heap.w1 (SafeRel.ValidLab.stoup (R := scPart (thr ℕ)) scPart_ret J)

open Pool Pool.UniformSwap Machine SilentTransfer

private abbrev before : sigD16.LTy := .prod loc key
private abbrev after : sigD16.LTy := .prod loc loc
private abbrev J := cell.prod old
private abbrev K := cell.prod (holds 0)

-- Initially pass the address through. In the remembering phase erase
-- the child's ID and store zero, overwriting even pointer-valued cells.
private def conv : Label (A := ℕ) after before :=
  .pair (.fst .stoup) (.slet (.snd .stoup) changeKey)

private theorem vh : CValidLab K conv J :=
  ((idEq K).fst.pair ((idEq K).snd.slet (CEqLab.refl equivariantD16 Heap.w1 ok.forget))).left

private theorem remembered (γ : (model ℕ).env []) (x : ℕ × ℕ) :
    conv.den γ (.inr x) = Tree.thrF (Store.write x.1 (.num 0) (Sum.inr x.1 : ℕ ⊕ ℕ)) := by
  change Tree.bind (changeKey.den γ x) (fun z => Tree.ret (Sum.inr z)) = _
  rw [convert, put_den]
  simp only [Store.write, Tree.thrF_node, Tree.bind_node, Tree.thrF_ret, Tree.ret_bind]

private theorem stored (γ : (model ℕ).env []) (x : ℕ × ℕ) :
    Labels.base conv γ (.inr x) = Store.write x.1 (.num 0) (.inr x.1) := by
  rw [Labels.base, remembered, Store.write, writeA,
    Tree.thrF_node_mk (S := (model ℕ).sig) (.inl SEOpD16.write) (x.1, .num 0)]
  refine (Tree.exits_node (S := (model ℕ).sig) (.inl SEOpD16.write) (x.1, .num 0) _).trans ?_
  simp only [Tree.thrF_ret, Tree.exits_ret]

private theorem initial (γ : (model ℕ).env []) (x : ℕ) : Labels.base conv γ (.inl x) = Tree.ret (.inl x) :=
  Tree.exits_ret _

private theorem ph : Labels.Private conv := by
  refine ⟨⟨trivial, trivial, (put_private 0).1, trivial⟩, ?_⟩
  rintro γ (x | x)
  · rw [initial]; exact Acts.ret _ _
  rw [stored]
  exact (Store.write_confined (w := Heap.single x.1 (.num 0)) (by simp)).1

private theorem ends : Terminates J conv := by
  rintro γ (x | x) w _
  · rw [initial]; exact not_diverges_ret _
  rw [stored]
  exact Store.write_ends

private theorem one : Labels.Single J conv := by
  rintro γ (x | x) w ⟨τ, o, mem⟩
  · rw [initial]
    refine ⟨not_faults_ret _, .inr ⟨_, ⟨∅, _, _, .ret _ _, rfl⟩, not_diverges_ret _, ?_⟩⟩
    rintro _ ⟨B, y, v, ex, rfl⟩
    obtain ⟨rfl, rfl, rfl⟩ := (exits_ret_iff _).mp ex
    rfl
  rw [stored]
  exact Store.write_one mem

private def spawn : Label (A := ℕ) (.prod done before) loc :=
  .lam (.fork UniformReserve.nothing UniformReserve.nothing UniformReserve.child
    (.detach (.var .z) (.app (.snd (.snd .stoup)) (.pair (.var (.s .z)) (.var .z)))))

private abbrev Code := (thr ℕ).Tr (Unit ⊕ (ℕ ⊕ (ℕ × ℕ)))

private def release (x i : ℕ) : Code :=
  Tree.node ⟨.inr .detach, i⟩ fun _ => Tree.ret (.inr (.inr (x, i)))

private abbrev f (x : ℕ) := (UniformReserve.nothing (Γ := [.base .loc])).at ((), x)

private theorem den (x : ℕ) :
    spawn.den () x = Tree.node (⟨.inr .fork, (f x, f x)⟩ : (thrSigF ℕ (thr ℕ).Fml (model ℕ).sig).Act)
      (Sum.elim (release x) fun _ => Tree.stopT) := by
  let back : CTm (thr ℕ) [.base .tid, .base .loc]
      (Comp.all9BA ([.base .tid, .base .loc] : Ctx sigD16)) (.prod done before) .reg :=
    .app (.snd (.snd .stoup)) (.pair (.var (.s .z)) (.var .z))
  change (CTm.fork UniformReserve.nothing UniformReserve.nothing UniformReserve.child
    (.detach (.var .z) back)).den ((), x) = _
  erw [Ref.CTm.den_fork]
  refine congrArg _ (funext ?_)
  rintro (i | _)
  · change (CTm.detach (.var .z) back).den (((), x), (thr ℕ).tidN.of i) = release x i
    erw [Ref.CTm.den_detach]
    have idVal : (model ℕ).val (Tm.lg (c := Comp.all9BA ([.base .tid, .base .loc] : Ctx sigD16)) (.var .z))
        (((), x), (thr ℕ).tidN.of i) = i := by
      simp only [Tm.lg, Tm.ren, Ref.Interpretation.val]
      rfl
    have ret : back.den (((), x), (thr ℕ).tidN.of i) = (Tree.ret (.inr (.inr (x, i))) : Code) := by
      simp only [back, Ref.CTm.den, Tm.lg, Tm.ren, Ref.Interpretation.val]
      rfl
    erw [idVal, ret]
    rfl
  exact Tree.ret_bind _ _

private abbrev t : Label (A := ℕ) (.prod done before) before := .pair spawn (.snd (.snd .stoup))

private abbrev u : Label (A := ℕ) (.prod done after) after :=
  .pair (.slet (Labels.edge conv) spawn) (.snd (.snd .stoup))

private def freshID (x : ℕ) (p : Part ℕ (Heap ℕ) (thr ℕ).Fml) (D : Finset ℕ) : Set (Entry ℕ before) :=
  {w | ∃ i ∉ D, w = (.inr (x, i), p)}

private theorem spawn_safe (x : ℕ) (p : Part ℕ (Heap ℕ) (thr ℕ).Fml) (D : Finset ℕ) (hx : supp () ∪ supp x ⊆ D) :
    (model ℕ).Mt.SafeDRev (thr ℕ).sem (fun _ => sumPost ∅ (freshID x p D)) (fun _ => ∅) D (spawn.den () x) p := by
  have hs := ((spawn.funSupports_den ()).apply x).mono (Finset.coe_subset.mpr hx)
  rw [den] at hs ⊢
  have unit : emp ∈ (thr ℕ).sem (f x) := rfl
  apply safeD_forkRev hs (thr_precise _) unit (join_comm (join_emp _))
  intro i fresh
  constructor
  · change (model ℕ).Mt.SafeDRev _ _ _ _ (Tree.stopT : Code) _
    rw [Tree.stopT_eq]
    exact safeD_stopRev (fun π _ => by rw [← Tree.stopT_eq, Tree.smul_stopT]) unit
  intro pp j
  have wh : Supports (↑(insert i D) : Set ℕ) (release x i) := by
    have h := Tree.supports_node_sub hs (Sum.inl i)
    erw [supp_inl, Nom.supp_name] at h
    simpa using h
  apply safeD_detachRev wh j (fun _ e => e)
  refine safeD_retRev ?_ ⟨i, fresh, rfl⟩
  exact (Tree.supports_node_sub wh PUnit.unit).mono (Finset.coe_subset.mpr
    (Finset.union_subset subset_rfl (supp_subset (fun _ _ => rfl))))

private theorem vs : CValidLab (.prod output J) spawn cell := by
  rintro ⟨⟩ x p mem D hx _
  apply (spawn_safe x p.1 D hx).conseq _ (fun _ => subset_rfl)
  rintro U ⟨a | z, r⟩ out
  · exact out.elim
  obtain ⟨i, _, e⟩ := out
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  exact ⟨∅, mem⟩

private theorem edgeValid : CEqLab E (.prod output K) (Labels.edge conv) (Labels.edge conv) (.prod output J) := by
  have step := CEqLab.refl (E := E) equivariantD16 Heap.w1 vh
  have i := idEq (.prod output K)
  apply i.fst.pair
  intro γ x p mem D hx hp
  rw [← CTm.den_slet_beta]
  exact (i.snd.slet step) γ x p mem D hx hp

private theorem vt : CValidLab (.prod output J) t J :=
  ((CEqLab.refl (E := E) equivariantD16 Heap.w1 vs).pair (idEq (.prod output J)).snd.snd).left

private theorem vu : CValidLab (.prod output K) u K :=
  ((edgeValid.slet (CEqLab.refl equivariantD16 Heap.w1 vs)).pair (idEq (.prod output K)).snd.snd).left

private theorem square : UniformDer.Square E output J K t u conv := by
  have left := edgeValid.slet (CEqLab.refl (E := E) equivariantD16 Heap.w1 vt)
  intro γ x p mem D hx hp
  have both := left γ x p mem D hx hp
  change RelAt E _ _ _ _ _ _ at both ⊢
  rw [CTm.den_slet_beta] at both
  have eq : (conv.ssubst u).den γ x = (t.ssubst (Labels.edge conv)).den γ x := by
    rw [CTm.den_ssubst_lab, CTm.den_ssubst_lab]
    cases x with
    | inl l =>
      change Tree.bind (Tree.ret _) _ = _
      rw [Tree.ret_bind]
      rfl
    | inr pair =>
      change Tree.bind (Tree.bind (changeKey.den γ pair) _) _ = Tree.bind (Tree.ret _) _
      rw [Tree.ret_bind, Tree.bind_assoc]
      change Tree.bind _ _ = (conv.ssubst (.snd .stoup)).den γ (.inr pair)
      rw [CTm.den_ssubst_lab]
      change Tree.bind _ _ = Tree.bind (Tree.bind (changeKey.den γ pair) _) _
      rw [Tree.bind_assoc]
      refine congrArg _ (funext fun y => ?_)
      change Tree.bind (Tree.ret _) _ = Tree.bind (Tree.ret _) _
      rw [Tree.ret_bind, Tree.ret_bind]
      rfl
  rw [eq]
  exact both

private def cost (e : Entry ℕ before) : ℕ := e.1.elim (fun _ => 1) (fun _ => 0)

private theorem rank (γ : (model ℕ).env []) (o : Obs) : LossRank J t conv γ o cost (fun z => supp z) := by
  cases γ
  refine ⟨fun _ _ _ h => h.mem, fun _ _ => Finset.subset_union_right, ?_, ?_⟩
  · rintro ⟨l | z, p⟩ _ π _ <;> exact le_rfl
  rintro ⟨l | z, p⟩ _ w back
  · left
    have m : w ∈ {u | cost u = 0} := by
      apply back.post vt
      intro D sub
      rw [supp_prod, supp_inl] at sub
      apply (spawn_safe l p D (Finset.union_subset (Finset.subset_union_left.trans sub)
        (Finset.subset_union_left.trans (Finset.subset_union_right.trans sub)))).conseq _ (fun _ => subset_rfl)
      rintro _ ⟨a | z, r⟩ h
      · exact trivial
      obtain ⟨_, _, hw⟩ := h
      change cost (z, r) = 0
      rw [hw]
      rfl
    exact m.trans_lt (Nat.zero_lt_one)
  have m : w ∈ ({(.inr z, p)} : Set (Entry ℕ before)) := by
    apply back.post vt
    intro D sub
    rw [supp_prod] at sub
    exact safeD_retRev (supports_ret_inr.mpr (SSA.Ref.supports_ret_of
      (Finset.subset_union_left.trans (Finset.subset_union_right.trans sub)))) rfl
  rw [Set.mem_singleton_iff.mp m]
  exact .inr ⟨le_rfl, subset_rfl⟩

example : CEqLab E output (.fix .stoup t) (conv.ssubst (.fix .stoup u)) J :=
  simulation_of_rank (idEq output).left vt vu vh ph ends one square rank

-- Neither locality nor joining applies to the two rounds.
example : ¬ conv.Pure ∧ ¬ u.Local ∧ ¬ Joined ∅ (t.den () (.inl 0)) := by
  refine ⟨?_, fun hu => hu.1.2, ?_⟩
  · intro pure
    obtain ⟨_, eq, _⟩ := pure.exists_map ()
    have bad := eq (.inr (0, 1))
    rw [remembered, Store.write, Tree.thrF_node] at bad
    exact Tree.ret_ne_node _ _ _ bad.symm
  intro join
  change Joined ∅ (spawn.den () 0) at join
  rw [den] at join
  have pending := (joined_node.mp join).2 (.inl 2)
  have leaves := (joined_node.mp pending).2 PUnit.unit
  have empty : insert 2 (∅ : Finset ℕ) = ∅ := (leaves 1).1 _ rfl
  simp at empty

private def memory : Part ℕ (Heap ℕ) (thr ℕ).Fml := (Heap.single 0 (.name 1), emp)
private abbrev first : Entry ℕ before := (.inl 0, memory)
private abbrev second : Entry ℕ before := (.inr (0, 2), memory)

private theorem erases (i : ℕ) (hi : i = 1 ∨ i = 2) : LostName conv () second i := by
  have own : 0 ∈ memory.1.dom := by simp [memory]
  refine ⟨.inr 0, memory.1.set 0 (.num 0), ?_, ?_⟩
  · rw [stored, Store.write_exit own]
    exact ⟨rfl, rfl⟩
  have no : supp (𝔸 := ℕ) (() : (model ℕ).env []) = ∅ :=
    Finset.subset_empty.mp (supp_subset fun _ _ => rfl)
  dsimp only [second, memory]
  rw [no, SSA.Std.set_single, supp_inr, supp_inr, supp_prod, supp_prod, Heap.supp_single, Heap.supp_single,
    Val.supp_num, Val.supp_name, supp_emp (L := Tok ℕ (thr ℕ).Fml)]
  rcases hi with rfl | rfl <;> simp [Nom.supp_name]

example : ¬ Retains J conv := by
  intro keep
  obtain ⟨y, v, ex, h⟩ := erases 2 (.inr rfl)
  have mem : (memory, Obs.none) ∈ J.at () second.1 := by change 0 ∈ memory.1.dom; simp [memory]
  exact (Finset.mem_sdiff.mp h).2 (keep () _ _ mem _ _ ex (Finset.mem_sdiff.mp h).1)

-- The root is 3. The empty observer lets the parent take three
-- consecutive steps, ending with thread 2 detached and still live.
private abbrev names : Finset ℕ := {0, 1, 3}
private abbrev watch := Pool.Env.still (Unit ⊕ (ℕ ⊕ (ℕ × ℕ))) (emp : Part ℕ (Heap ℕ) (thr ℕ).Fml)
private abbrev initialPool := Cfg.one Tbl.nil 3 (spawn.den () 0) memory none

private theorem known : supp first ⊆ names := by
  dsimp only [first, memory]
  rw [supp_prod, supp_inl, Nom.supp_name, supp_prod, Heap.supp_single, Val.supp_name,
    supp_emp (L := Tok ℕ (thr ℕ).Fml)]
  simp [names, Finset.insert_subset_iff]

private theorem support : supp first.1 ∪ supp first.2 ⊆ names := by
  rw [← supp_prod]
  exact known

private theorem start : Start watch names Tbl.nil 3 memory none .unit :=
  start_still (by simp [supp_emp]) (by simp [names]) (Finset.subset_union_right.trans support)

-- As in RunBind.Example.live_exit, leave the child unscheduled.
private theorem live :
    ∃ U σ, (sys (model ℕ).Mt (thr ℕ).sem watch).SReach (names, initialPool, .unit) (U, σ, .unit) ∧
      2 ∈ σ.pool.dom ∧ σ.th.val 2 = none ∧ σ.out.val 3 = some (.inr second.1, memory) := by
  let F := f 0
  let B := initialPool.toTbl.thIns 2 (F, .running)
  let owned := (memory.1, (hdl (Heap ℕ) 2 F).2)
  have split : Join memory (hdl (Heap ℕ) 2 F) owned := ⟨join_emp _, join_comm (join_emp _)⟩
  have fit : FitsAt (thr ℕ).sem initialPool emp memory := fitsAt_one (join_emp _)
  let a := ((((initialPool.setThr 2 Tree.stopT emp).withTbl B).setThr 3 (release 0 2) owned).setTok 2 F)
  have fork : Pool.Step (model ℕ).Mt (thr ℕ).sem initialPool emp 3 {2} {2} a := by
    have here : initialPool.pool.val 3 = some (spawn.den () 0, memory) := FMap.val_single_self 3 _
    rw [den] at here
    exact .fork here (thr_precise F) rfl (join_comm (join_emp _))
      (show 2 ∉ ({3} : Finset ℕ) by simp) (Finset.notMem_empty _) (.fork 2 F rfl split) fit.prod
      (Finset.notMem_empty _)
  let root : Code := Tree.ret (.inr second.1)
  let b := (a.withTbl (B.thDel 2)).setThr 3 root memory
  have detach : Pool.Step (model ℕ).Mt (thr ℕ).sem a emp 3 ∅ ∅ b :=
    .detach (show a.pool.val 3 = some (release 0 2, owned) from FMap.val_insert_self ..)
      (.detach 2 F .running split (fun _ h => h) (FMap.val_insert_self ..) rfl)
  let c := (b.dropThr 3).putOut 3 (.inr second.1) memory
  have ret : Pool.Step (model ℕ).Mt (thr ℕ).sem b emp 3 ∅ ∅ c := .ret (FMap.val_insert_self ..)
  have apart : Disjoint {2} (names ∪ supp memory.1) := by
    simp [names, memory, Heap.supp_single, Val.supp_name]
  obtain ⟨_, fa⟩ := fork.fits ⟨_, fit⟩
  obtain ⟨_, fb⟩ := detach.fits ⟨_, fa⟩
  refine ⟨_, c, ((Relation.ReflTransGen.single (r := (sys (model ℕ).Mt (thr ℕ).sem watch).step)
    (EStep.mk (D := names) (q := .unit) (part := watch.part) fit fork apart)).tail
      (.mk fa detach (Finset.disjoint_empty_left _))).tail (.mk fb ret (Finset.disjoint_empty_left _)),
    ?_, FMap.val_erase_self .., FMap.val_insert_self ..⟩
  change 2 ∈ (insert 3 (insert 3 (insert 2 initialPool.pool.dom))).erase 3
  simp

private theorem feedback : Feedback t () first second := by
  obtain ⟨U, σ, path, _, _, out⟩ := live
  have once : Tree.rounds (t.den ()) 1 first.1 = spawn.den () 0 := by
    rw [Tree.rounds]
    have inj : Sum.elim (fun y : Unit => Tree.ret (.inl y)) (Tree.rounds (t.den ()) 0) = Tree.ret := by
      funext z
      cases z <;> rfl
    rw [inj, Tree.bind_ret]
    rfl
  refine ⟨watch, inferInstance, names, .unit, 3, Tbl.nil, none, (U, σ, .unit), ?_, start,
    ⟨_, fitsAt_one (join_emp _)⟩, ?_, out⟩
  · exact Finset.union_subset (supp_subset fun _ _ => rfl)
      (Finset.subset_union_left.trans support)
  rw [once]
  exact path.reach

private theorem admitted : first ∈ postD J () Obs.none := by
  refine ⟨∅, ?_⟩
  change 0 ∈ memory.1.dom
  simp [memory]

example : NewLoss J t conv () Obs.none second first ∧ ¬ FeedbackWithin J t := by
  have absent : 2 ∉ names := by simp [names]
  have lost := erases 2 (.inr rfl)
  refine ⟨⟨admitted, first, admitted, .refl, .single feedback, feedback.mem vt admitted,
    2, fun h => absent (known h), lost⟩, ?_⟩
  intro bound
  have b := bound () Obs.none names first.1 memory (supp_subset fun _ _ => rfl) ⟨admitted, known⟩
  have v := b.validRuns (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)
  obtain ⟨U, σ, path, _, _, out⟩ := live
  have h := v.runs watch _ _ 3 _ _ subset_rfl start (stopOk_empty _) ⟨_, fitsAt_one (join_emp _)⟩ U σ _ path.reach
  exact absent ((h.out _ _ _ out).2.2 lost.mem)

end
end SSA.Designated.SC.Std.PrivateStore
