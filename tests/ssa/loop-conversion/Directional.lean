module

import Silmaril.SSA.LoopConversion.SilentTransfer.Directional.Thms
import Silmaril.SSA.LoopConversion.Alternatives.Thms
import Silmaril.SSA.KrishnaswamiDetThru.Thread.DetThruFlip.Thms
import Silmaril.SSA.KrishnaswamiDetThruAll.Thread.DetThruLoop.Thms
import Silmaril.SSA.LoopConversion.Reset.Thms
import all tests.ssa.«loop-conversion».SingleOutcome

/-! Strict inclusion on Neel Krishnaswami’s SC heap. The old program
still loses an ID on every round. The new one can also return early.
Only this test imports the private fixtures of `SingleOutcome`.
See [the notice](../../../NOTICES/KrishnaswamiSSA/README.md)
and [the guide](../../../docs/ssa/ssa-v2/comparisons/loop-directional.md). -/

namespace SSA.Designated.SC.Std.PrivateStore.Repeated

open Designated.Ref SSA.Std LoopConversion Nom SepAlg Pool Machine SilentTransfer
open RunEffects.Judgment
open scoped ProdAlg
noncomputable section

local instance : SepAlg (Tok ℕ (thr ℕ).Fml) := (inferInstance : NomSepAlg ℕ (Tok ℕ (thr ℕ).Fml)).toSepAlg
local instance : SepAlg (Part ℕ (Heap ℕ) (thr ℕ).Fml) :=
  (inferInstance : NomSepAlg ℕ (Part ℕ (Heap ℕ) (thr ℕ).Fml)).toSepAlg

private abbrev early : Label (A := ℕ) (.prod done loc) loc := .lam (.app (.fst .stoup) .unit)
private abbrev extra := Labels.choose u early
private abbrev maybeExit : Label (A := ℕ) done key := conv.ssubst (.fix .stoup extra)

private theorem early_ok : CValidLab (.prod output K) early K := by
  intro γ x q _ D hx _
  have s := (early.funSupports_den γ).apply x
  exact safeD_retRev (s.mono (Finset.coe_subset.mpr hx)) ⟨∅, trivial⟩

private theorem extra_ok : CValidLab (.prod output K) extra K := by
  intro γ x q m D hx hp
  rw [extra, Labels.choose_den]
  exact (model ℕ).flipS.safeD_choice (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)
    (vu γ x q m D hx hp) (early_ok γ x q m D hx hp)

private theorem branch_le : Labels.Ordered K u extra := by
  intro γ x q m D hx hp
  let F := (model ℕ).flipS
  let k := F.pick (u.den γ x) (early.den γ x)
  have su := ((u.funSupports_den γ).apply x).mono (Finset.coe_subset.mpr hx)
  have se := ((early.funSupports_den γ).apply x).mono (Finset.coe_subset.mpr hx)
  have le := V54a6cc9d.Machine.Sched.leRet_ret_flip F Heap.w1 mt_equivariant mt_noInvent
    (thr ℕ).sem_smul (Model.mt_not_blocked not_blocked) (.inl rfl) D q.1
  have a := (CEqLab.refl (E := E) equivariantD16 Heap.w1 vu γ x q m D hx hp).2.2.1.valid
  have b := (CEqLab.refl (E := E) equivariantD16 Heap.w1 extra_ok γ x q m D hx hp).2.2.1.valid
  have fromLeft : Tree.bind (Tree.ret F.l) k = u.den γ x := (Tree.ret_bind ..).trans (F.pick_l ..)
  rw [extra, Labels.choose_den] at b ⊢
  rw [← fromLeft] at a
  have cmp := le.bind_left Heap.w1 (Model.mt_persAct localActD16 Heap.w1) mt_equivariant mt_noInvent
    (thr ℕ).sem_smul (F.funSupports_pick su se) subset_rfl a b
  rwa [fromLeft] at cmp

private theorem weaker : Labels.Ordered J (t.ssubst (Labels.edge conv)) (conv.ssubst extra) := by
  intro γ x q m D hx hp
  refine (square γ x q m D hx hp).2.2.1.trans ?_
  rw [CTm.den_ssubst_lab, CTm.den_ssubst_lab]
  have env := Finset.subset_union_left.trans hx
  have hc := (valid.forget γ x q m D hx hp).names equivariantD16 Heap.w1 env hp
  refine LeR.bind_right Heap.w1 (Model.mt_persAct localActD16 Heap.w1) mt_equivariant mt_noInvent
    (thr ℕ).sem_smul (Q := Machine.namesPost (postD K γ q.2)) (fun _ _ h _ he => ⟨he.1, he.2.trans h⟩)
    (fun _ _ _ => subset_rfl) (u.funSupports_den γ) (extra.funSupports_den γ) env hc ?_
  rintro U z p sub hz ⟨⟨O, hin⟩, hpart⟩
  exact branch_le γ z (p, q.2.set O) hin U (Finset.union_subset (env.trans sub) (SSA.Ref.supp_of_supports_ret hz)) hpart

private theorem refines : Labels.Ordered J left maybeExit :=
  backward_of_single (idEq output).left vt extra_ok valid.forget priv ends one weaker

private abbrev cfg (x : (thr ℕ).Tr Unit) : State Unit := Cfg.one Tbl.nil 3 x memory none
private abbrev finish : State Unit := V54a6cc9d.SC.Pool.Cfg.done Tbl.nil 3 () memory none

-- Include the actual write and the right choice in the internal prefix.
private theorem stepHere (D : Finset ℕ) {k : (model ℕ).sig.Kind} {v : (model ℕ).sig.Arg k}
    (next : (model ℕ).sig.Ret k → (thr ℕ).Tr Unit) (y : (model ℕ).sig.Ret k)
    (act : (model ℕ).Mt.ActStep ⟨k, v⟩ memory.1 ∅ y memory.1) :
    ∃ U, (system Unit).SReach (D, cfg (Tree.node ⟨.inl k, v⟩ next), .unit) (U, cfg (next y), .unit) := by
  let code : (thr ℕ).Tr Unit := Tree.node ⟨.inl k, v⟩ next
  have here : (cfg code).pool.val 3 = some (code, memory) := FMap.val_single_self ..
  have fit : FitsAt (thr ℕ).sem (cfg code) emp memory := fitsAt_one (join_emp _)
  obtain ⟨_, rest, j⟩ := Cfg.take_thr fit.prod here
  have base : Pool.Step (model ℕ).Mt (thr ℕ).sem (cfg code) emp 3 ∅
      (supp memory.1 ∪ supp (y, memory.1)) ((cfg code).setThr 3 (next y) memory) :=
    .base here rest j act j.1
  rw [cfg, Cfg.setThr_oneD16] at base
  exact ⟨_, .single (.mk fit base (Finset.disjoint_empty_left _))⟩

private abbrev F := (model ℕ).flipS
private def next (b : (model ℕ).sig.R F.ch) : (thr ℕ).Tr Unit :=
  Tree.bind (F.pick (u.den () 0) (early.den () 0) b) (Sum.elim Tree.ret (Tree.dagger (extra.den ())))

private theorem unfoldNew : maybeExit.den () (0, 1) =
    writeThen (Tree.node ⟨.inl F.ch.kind, F.ch.arg⟩ next) := by
  rw [maybeExit, CTm.den_ssubst_lab, convert, putNext]
  change writeThen (Tree.bind (Tree.dagger (extra.den ()) 0) Tree.ret) = _
  rw [Tree.bind_ret, Tree.dagger_fix]
  conv_lhs => enter [1,1]; rw [extra, Labels.choose_den]
  rw [Tree.bind_assoc, F.thrF_op_bind]
  rfl

private theorem returns : ∃ D, (system Unit).SReach (names 1, root maybeExit, .unit) (D, finish, .unit) := by
  have w : (model ℕ).Mt.ActStep (writeA 0 (.num 0)) memory.1 ∅ PUnit.unit memory.1 := by
    refine ⟨{Res.mk ∅ (PUnit.unit, memory.1)}, ?_, Set.mem_singleton _,
      Finset.empty_subset _, Finset.disjoint_empty_left _⟩
    refine ((mt_step SEOpD16.write (0, .num 0) memory.1).trans (step_writeD16 ..)).trans ?_
    rw [ite_eq_left (by simp), SSA.Std.set_single]
    rfl
  have flip : (model ℕ).Mt.ActStep F.ch memory.1 ∅ F.r memory.1 :=
    ⟨_, F.step_eq _, .inr rfl, Finset.empty_subset _, Finset.disjoint_empty_left _⟩
  have done : next F.r = Tree.ret () := by
    rw [next, F.pick_r]
    change Tree.bind (Tree.ret (Sum.inl ())) _ = _
    rw [Tree.ret_bind]
    rfl
  rw [root, unfoldNew]
  obtain ⟨U, hw⟩ := stepHere (names 1) (fun _ => Tree.node ⟨.inl F.ch.kind, F.ch.arg⟩ next) _ w
  obtain ⟨V, hc⟩ := stepHere U next F.r flip
  rw [done] at hc
  obtain ⟨W, hr⟩ : ∃ W, (system Unit).SReach (V, cfg (Tree.ret ()), .unit) (W, finish, .unit) :=
    Vb0560279.SC.Pool.sreach_ret_done ⟨_, fitsAt_one (join_emp _)⟩
  exact ⟨W, (hw.trans hc).trans hr⟩

-- Give a stronger postcondition to the unmodified fork and detach.
-- Every right return is legal as before. No left return is legal.
private def never : LTyR (thr ℕ).parts [] done :=
  .arr _ ⟨fun _ => ∅, fun _ _ _ m => m⟩ Fx.one

private theorem noLeft : CValidLab (.prod never J) spawn K := by
  rintro ⟨⟩ x p mem D hx _
  have hs := ((spawn.funSupports_den ()).apply x).mono (Finset.coe_subset.mpr hx)
  rw [den, launch] at hs ⊢
  have unit : emp ∈ (thr ℕ).sem (f x) := rfl
  apply safeD_forkRev hs (thr_precise _) unit (join_comm (join_emp _))
  intro i _
  constructor
  · change (model ℕ).Mt.SafeDRev _ _ _ _ (Tree.stopT : Code) _
    rw [Tree.stopT_eq]
    exact safeD_stopRev (fun π _ => by rw [← Tree.stopT_eq, Tree.smul_stopT]) unit
  intro pp j
  have wh : Supports (↑(insert i D) : Set ℕ) (release i (Tree.ret (.inr (x, i)) : Code)) := by
    have h := Tree.supports_node_sub hs (Sum.inl i)
    erw [supp_inl, Nom.supp_name] at h
    simpa using h
  apply safeD_detachRev wh j (fun _ e => e)
  refine safeD_retRev ?_ ⟨∅, Heap.mem_dom_of_eq_some mem⟩
  exact (Tree.supports_node_sub wh PUnit.unit).mono (Finset.coe_subset.mpr
    (Finset.union_subset subset_rfl (supp_subset (fun _ _ => rfl))))

private theorem noReturn : CValidLab never left J := by
  have body := (CEqLab.refl (E := E) equivariantD16 Heap.w1 noLeft).slet
    (CEqLab.refl equivariantD16 Heap.w1 valid.forget)
  exact ((idEq never).fix body).left

private theorem noMatch : ¬ ∃ D, (system Unit).Reach (names 1, root left, .unit) (D, finish, .unit) := by
  rintro ⟨D, steps⟩
  have hv := noReturn () (0, 1) (memory, Obs.none) (admittedHere 1) (names 1) (input 1) (owns 1)
  have vr := hv.validRuns (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)
  have ok := vr.runs (still Unit) _ _ 3 _ _ subset_rfl (start 1) (stopOk_empty _)
    ⟨_, fitsAt_one (join_emp _)⟩ D finish _ steps
  have out : finish.out.val 3 = some ((), memory) := FMap.val_insert_self ..
  obtain ⟨_, hn⟩ := (ok.out _ _ _ out).2
  exact hn

private theorem noConverse : ¬ Labels.Ordered J maybeExit left := by
  intro h
  obtain ⟨D, path⟩ := returns
  have le := h () (0, 1) (memory, Obs.none) (admittedHere 1) (names 1) (input 1) (owns 1)
  obtain ⟨U, back⟩ := V54a6cc9d.SC.Pool.LeRet.sreach_end le subset_rfl (start 1)
    ⟨_, fitsAt_one (join_emp _)⟩ path V54a6cc9d.SC.Pool.Cfg.done_pool
  exact noMatch ⟨U, back.reach⟩

private theorem asymmetric : ¬ Labels.Ordered J (conv.ssubst extra) (t.ssubst (Labels.edge conv)) :=
  fun h => noConverse (forward (idEq output).left vt extra_ok valid.forget priv ends h)

private theorem noSquare : ¬ UniformDer.Square E output J K t extra conv :=
  fun sq => asymmetric fun γ x q m D hx hp => (sq γ x q m D hx hp).2.2.2

private theorem unguarded : ¬ (Retains J conv ∨ FeedbackWithin J t ∨ ∀ γ x, Pool.UniformSwap.Joined ∅ (t.den γ x)) :=
  fun h => h.elim notRetained fun r => r.elim notBounded fun joined => pending (joined () (0, 1))

private theorem stillLoses :
    (∃ path : ℕ → Head, (path 0).val = (names 1, root left, 1) ∧ ∀ n, grows (path n) (path (n + 1))) ∧
      (system Unit).Div (names 1, root maybeExit, .unit) := by
  have le := refines () (0, 1) (memory, Obs.none) (admittedHere 1) (names 1) (input 1) (owns 1)
  exact ⟨repeatedLoss, V54a6cc9d.SC.Pool.LeRet.div_start le subset_rfl (start 1)
    ⟨_, fitsAt_one (join_emp _)⟩ scDiv.1⟩

-- Apply the directional RA conclusions, then witness the extra return
-- at the same initial memory and current view as before.
private theorem strictRA :
    RAOpenRuns.FillLe native (thr ℕ).sem (Label.ty output J) ∅ (Label.fill left) (Label.fill maybeExit) ∧
    ¬ RAOpenRuns.FillLe native (thr ℕ).sem (Label.ty output J) ∅ (Label.fill maybeExit) (Label.fill left) :=
  ⟨backward_ra_of_single (idEq output).left vt extra_ok valid.forget priv ends one weaker native,
    fun rev => noConverse (Label.le_iff.mp ((RAOpenRuns.fillLe_iff native).mp rev))⟩

private theorem closedLeRA :
    RARunContexts.CtxLe native (thr ℕ).sem (Label.ty output J) ∅ (Label.fill left) (Label.fill maybeExit) :=
  backward_ra_closed_of_single (idEq output).left vt extra_ok valid.forget priv ends one weaker native

private theorem extraTyped : CValidLab output maybeExit J := by
  intro γ x p mem D env hp
  rw [maybeExit, ← CTm.den_slet_beta]
  exact (((idEq output).fix (CEqLab.refl equivariantD16 Heap.w1 extra_ok)).slet
    (CEqLab.refl equivariantD16 Heap.w1 valid.forget)).left γ x p mem D env hp

private theorem readyHere (p : Label (A := ℕ) done key) (v : CValidLab output p J) :
    RAOpenRuns.Ready native (thr ℕ).sem (still Unit) ((names 1, root p, .unit), RAOpenRuns.History.init native memory.1) := by
  have st := start (X := Unit) 1
  have safe := v () (0, 1) (memory, Obs.none) (admittedHere 1) (names 1) (input 1) (owns 1)
  have fit : FitsAt (thr ℕ).sem (root p) emp memory := fitsAt_one (join_emp _)
  have vr := safe.validRuns (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)
  exact RAOpenRuns.start vr subset_rfl st (stopOk_empty _) ⟨_, fit⟩
    (RAOpenRuns.initial native fit.prod ((st.known vr.sup).supp_whole fit))

private theorem extraReturnRA :
    (∃ D h, raRun.Reach ((names 1, root maybeExit, .unit), RAOpenRuns.History.init native memory.1)
      ((D, finish, .unit), h)) ∧
    ¬ (∃ D h, raRun.Reach ((names 1, root left, .unit), RAOpenRuns.History.init native memory.1)
      ((D, finish, .unit), h)) := by
  constructor
  · obtain ⟨D, steps⟩ := returns
    exact ⟨D, (RAOpenRuns.reach_iff RAOpenRuns.external_compatible (readyHere maybeExit extraTyped)).mpr steps.reach⟩
  rintro ⟨D, run⟩
  exact noMatch ⟨D, (RAOpenRuns.reach_iff RAOpenRuns.external_compatible (readyHere left loops.left)).mp run⟩

-- Invoke the changed loop once on the admitted cell and a current view.
private abbrev arg : ((model ℕ).env [] × (model ℕ).lab key) × Obs := (((), (0, 1)), Obs.none)
private abbrev invoke (r : Fill ℕ (model ℕ).sig (thr ℕ).Fml (Label.holes (model ℕ) [] key done)) : (thr ℕ).Tr Unit :=
  r .unit arg

private theorem useHole :
    V4b3f8f5b.SC.Pool.HoledRuns (model ℕ).Mt (thr ℕ).sem (Label.ty output J)
      invoke (fun _ => Set.univ) (fun _ => ∅) (names 1) memory := by
  have hx : supp (𝔸 := ℕ) arg ⊆ names 1 := by
    rw [arg, supp_prod, supp_prod, Obs.supp_eq, Finset.union_empty]
    exact input 1
  exact .hole (H := Label.holes (model ℕ) [] key done) (k := .unit) (γ := arg) (p₁ := memory) (f := emp)
    (join_emp memory) (admittedHere 1)
    hx (owns 1) (fun _ => Set.subset_univ _)

private theorem currentHere :
    native.CurAt (native.vlift memory.1) memory.1 (native.lift memory.1) :=
  ⟨_, ⟨emp, join_comm (join_emp _)⟩, native.erase_lift _, native.cur_lift _⟩

private abbrev outcomes (p : Label (A := ℕ) done key) :=
  SSA.Refinement.ClosedOverPlus.closed native (invoke (Label.fill p)) (native.vlift memory.1) (native.lift memory.1)

private theorem appliedClosed : OutLe (outcomes left) (outcomes maybeExit) :=
  closedLeRA.test (Φ := invoke) useHole currentHere

private theorem appliedOpen :
    RAOpenRuns.LeRet native (thr ℕ).sem (names 1) (left.den () (0, 1)) (maybeExit.den () (0, 1)) memory :=
  RAOpenRuns.holed (Φ := invoke) (thr ℕ).sem_smul strictRA.1 closedLeRA.left closedLeRA.right useHole (Finset.empty_subset _)

end
end SSA.Designated.SC.Std.PrivateStore.Repeated
