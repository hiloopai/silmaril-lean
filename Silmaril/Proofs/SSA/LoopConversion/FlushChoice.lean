module

public import Silmaril.SSA.LoopConversion.Flush.Choice.Defs
public import Silmaril.SSA.LoopConversion.Flush.Thms
public import Silmaril.SSA.LoopConversion.Cuts.Thms

import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.LePoolR.Thms

/-! Select a branch and distinguish the loops by the idle observer. -/

public section
namespace SSA.Designated.SC.Std.Flush.Choice.Proofs
open Designated.Ref SSA.Std Nom SepAlg LoopConversion
open scoped ProdAlg

noncomputable section

private theorem evaluate (γ : (model ℕ).env Γ) (x : Val ℕ) :
    address (ξ := ξ) addr γ x = γ.2 ∧ value (ξ := ξ) rhs γ x = x := by
  unfold address value addr rhs ξ
  lg_simp
  rw [val_var_s, val_var_z, val_var_z]
  exact ⟨rfl, rfl⟩

theorem updates : Updates (ξ := ξ) addr rhs old synced := by
  rintro γ x q ⟨i, hi⟩
  rw [(evaluate γ x).1, (evaluate γ x).2]
  exact ⟨Heap.mem_dom_of_eq_some hi, by change (q.1.1.set γ.2 x).val γ.2 = _; simp [Heap.set_val]⟩

theorem retains : Retains (ξ := ξ) addr rhs old := by
  rintro γ x q ⟨i, hi⟩ a e
  rw [(evaluate γ x).1] at e
  rw [Option.some.inj (e.symm.trans hi), Val.supp_num]
  exact Finset.empty_subset _

theorem cell_exit (i j : ℕ) :
    (model ℕ).Mt.Exits (Labels.base writeParam ((), 4) (.num j)) (Heap.single 4 (.num i))
      ∅ (.num j) (Heap.single 4 (.num j)) := by
  rw [writeParam, Flush.base, (evaluate _ _).1, (evaluate _ _).2, Store.write_exit (by simp)]
  exact ⟨rfl, by simp [Heap.single, set_set]⟩

private theorem jump_den (b : Bool) (γ : (model ℕ).env Γ) (x : Val ℕ) :
    (jump b).den (γ, x) = Tree.ret (if b then .inl x else .inr x) := by
  cases b <;> simp only [jump, Bool.false_eq_true, ↓reduceIte, CTm.den] <;> lg_simp <;> rw [val_var_z]

private theorem branch (b : Bool) : CValidReg (LTyR.prod old old).wk (jump b) numbers := by
  rintro ⟨γ, x⟩ q hq D hd hp
  have hn := supports_denD (jump b) (γ, x) hd
  unfold SafeAt
  rw [postD_wk, jump_den]
  rw [jump_den] at hn
  apply Machine.safeD_retRev hn
  obtain ⟨O, ho⟩ := q.2.exists_set
  refine ⟨O, ?_⟩
  rw [ho]
  cases b <;> exact hq

theorem either_valid : CValidLab (.prod old old) either old := by
  intro γ x q hq D hd hp
  have ok := cValidReg_choice_iff.mpr ⟨branch true, branch false⟩ (γ, x) q hq D (by rwa [supp_prod]) hp
  unfold SafeAt at ok
  rw [postD_wk] at ok
  exact ok

private abbrev E := PoolOrders.SC.Std.poolEq ℕ
private theorem idEq (m) (M : LTyR (thr ℕ).parts Γ m) :
    CEqLab (ξ := ξ) E M .stoup .stoup M :=
  CEqLab.refl equivariantD16 Heap.w1 (SafeRel.ValidLab.stoup (R := scPart (thr ℕ)) scPart_ret M)

theorem back_valid : CValidLab (.prod old synced) back synced := (idEq _ (.prod old synced)).snd.left

-- Either jump refines the choice, also with a common valid continuation.
private theorem select (b : Bool) {k} {K : LTyR (thr ℕ).parts Γ k}
    {c : CTm (thr ℕ) Γ ξ k (.lab (.prod arg arg))} (vc : CValidLab K c (.prod old old)) :
    Labels.Ordered old ((if b then .fst .stoup else back : round).ssubst c) (either.ssubst c) := by
  intro γ x q hq D hd hp
  have names : supp (𝔸 := ℕ) (γ, x) ⊆ D := by rwa [supp_prod]
  let j : round := if b then .fst .stoup else back
  have vj : CValidLab (.prod old old) j old := by
    cases b
    · exact (idEq _ (.prod old old)).snd.left
    · exact (idEq _ (.prod old old)).fst.left
  have cmp : PoolLeAtR (jump b) (.choice (jump true) (jump false)) numbers := by
    cases b
    · exact poolLeAtR_choice_right equivariantD16 noInventD16 Heap.w1 not_blocked _ (branch false)
    · exact poolLeAtR_choice_left equivariantD16 noInventD16 Heap.w1 not_blocked (branch true) _
  have ord := cmp.leR (branch b) (cValidReg_choice_iff.mpr ⟨branch true, branch false⟩)
    (γ, x) q hq D names hp
  have eq : (jump b).den (γ, x) = j.den γ x := by rw [jump_den]; cases b <;> rfl
  rw [eq] at ord
  rw [CTm.den_ssubst_lab, CTm.den_ssubst_lab]
  have cont := CEqLab.refl (E := E) equivariantD16 Heap.w1 vc
  exact Pool.LeRet.bind_left Heap.w1 (Model.mt_persAct localActD16 Heap.w1) mt_equivariant mt_noInvent
    (thr ℕ).sem_smul (c.funSupports_den γ) (Finset.subset_union_left.trans hd) ord
    (cont.slet (CEqLab.refl equivariantD16 Heap.w1 vj) γ x q hq D hd hp).2.2.1.valid
    (cont.slet (CEqLab.refl equivariantD16 Heap.w1 either_valid) γ x q hq D hd hp).2.2.1.valid

theorem round_le : Labels.Ordered old (writeParam.ssubst back) (either.ssubst (Labels.edge writeParam)) := by
  have i := idEq _ (.prod old synced)
  have r := CEqLab.refl (E := E) equivariantD16 Heap.w1 (total addr rhs updates).forget
  have tail : CValidLab (.prod old synced) (Labels.edge writeParam) (.prod old old) := by
    refine (i.fst.pair (s' := writeParam.ssubst (.snd .stoup)) ?_).left
    intro γ x q hq D hd hp
    rw [CTm.den_ssubst_lab]
    exact i.snd.slet r γ x q hq D hd hp
  intro γ x q hq D hd hp
  have y := select false tail γ x q hq D hd hp
  rw [CTm.den_ssubst_lab] at y
  change Pool.LeRet _ _ _ (Tree.bind (Tree.ret (Sum.inr x : Val ℕ ⊕ Val ℕ)) _) _ _ at y
  rw [Tree.ret_bind] at y
  exact y

theorem loop_le : Labels.Ordered old (writeParam.ssubst (.fix .stoup back)) (.fix .stoup either) :=
  Flush.forward addr rhs updates (idEq _ old).left either_valid back_valid round_le

private theorem exits : Labels.Ordered old .stoup (.fix .stoup either) := by
  have i := idEq _ old
  have y := select true (i.pair (i.fix (CEqLab.refl equivariantD16 Heap.w1 either_valid))).left
  intro γ x q hq D hd hp
  have ht := y γ x q hq D hd hp
  rw [CTm.den_ssubst_lab, CTm.den_ssubst_lab] at ht
  change Pool.LeRet _ _ _ (Tree.bind (Tree.ret (Sum.inl x : Val ℕ ⊕ Val ℕ)) _) _ _ at ht
  rw [Tree.ret_bind] at ht
  change Pool.LeRet _ _ _ (Tree.ret x) (Tree.bind (Tree.dagger (either.den γ) x) Tree.ret) _
  rw [Tree.bind_ret, Tree.dagger_fix]
  convert ht using 2 <;> try rfl
  funext z
  cases z with
  | inl _ => rfl
  | inr a => exact (Tree.bind_ret (Tree.dagger (either.den γ) a)).symm

theorem admitted (i j : ℕ) : (part i, Obs.none) ∈ old.at env (.num j) :=
  ⟨i, single_val_self _ _⟩

private theorem known (i j : ℕ) : supp (𝔸 := ℕ) (part i) ⊆ names i j :=
  Finset.subset_union_right.trans (Finset.subset_insert ..)

private theorem setup (i j : ℕ) : Pool.Start observer (names i j) Pool.Tbl.nil 0 (part i) none .unit :=
  Pool.start_still (by simp [supp_emp]) (Finset.mem_insert_self ..) (known i j)

private theorem fits (b : (thr ℕ).Tr (Val ℕ)) (i : ℕ) :
    Pool.Fits (thr ℕ).sem (Pool.Cfg.one .nil 0 b (part i) none) emp :=
  ⟨_, Pool.fitsAt_one (join_emp _)⟩

theorem separation (i j : ℕ) :
    Pool.Ends (model ℕ).Mt (thr ℕ).sem observer (names i j) (start (.fix .stoup either) i j) .unit (finish i j) .unit ∧
    ¬ ∃ σ, Pool.Ends (model ℕ).Mt (thr ℕ).sem observer (names i j)
      (start (writeParam.ssubst (.fix .stoup back)) i j) .unit σ .unit := by
  let q := (part i, Obs.none)
  let x := Val.num j (𝔸 := ℕ)
  let D := names i j
  have he : supp env ∪ supp x ⊆ D := Finset.subset_union_left.trans (Finset.subset_insert ..)
  have hp := known i j
  have hs := setup i j
  constructor
  · have incl := exits env x q (admitted i j) D he hp
    apply incl.shows.ends observer D .unit 0 .nil none subset_rfl hs (Pool.stopOk_empty none) (fits _ i)
    let r := start .stoup i j
    have get : r.pool.val 0 = some (Tree.ret x, part i) := by simp [r, start, Pool.Cfg.one, x, CTm.den]
    obtain ⟨z, hz⟩ := fits (Tree.ret x) i
    have step : Pool.Step (model ℕ).Mt (thr ℕ).sem r emp 0 ∅ ∅ (finish i j) := by
      unfold finish
      rw [← Pool.Cfg.one_dropThr_putOut .nil 0 (Tree.ret x) (part i) (part i) none x]
      exact .ret get
    exact ⟨rfl, _, Relation.ReflTransGen.single (.inl (.mk hz step (Finset.disjoint_empty_left _)))⟩
  · rintro ⟨σ, ended⟩
    have spin : (CTm.fix .stoup back).den env = fun _ => ⊥ := by
      funext a
      change Tree.bind (Tree.dagger (fun z : Val ℕ => Tree.ret (.inr z)) a) _ = _
      rw [Tree.dagger_silent (next := fun z => z) (fun _ => rfl), Tree.bot_bind]
    unfold start at ended
    rw [CTm.den_ssubst_lab, spin] at ended
    have quiet := Labels.silent_of_private (l := arg) equivariantD16 noInventD16 Heap.w1 localActD16
      Store.bridge.i0 (private_flush addr rhs) (total addr rhs updates)
    have incl := quiet env x q (admitted i j) D he hp
    obtain ⟨em, _, run⟩ :=
      incl.shows.ends observer D .unit 0 .nil none subset_rfl hs (Pool.stopOk_empty none) (fits _ i) σ .unit ended
    have get := Pool.reach_keeps_bot (t := 0) (p := part i) run (by simp [Pool.Cfg.one, q])
    have live := FMap.mem_dom_of_eq_some get
    rw [em] at live
    exact Finset.notMem_empty _ live

theorem not_loop_le : ¬ Labels.Ordered old (.fix .stoup either) (writeParam.ssubst (.fix .stoup back)) := by
  intro ord
  have o := ord env (.num 7) (part 0, Obs.none) (admitted 0 7) (names 0 7)
    (Finset.subset_union_left.trans (Finset.subset_insert ..)) (known 0 7)
  obtain ⟨yes, no⟩ := separation 0 7
  exact no ⟨_,
    o.shows.ends observer _ .unit 0 .nil none subset_rfl (setup 0 7) (Pool.stopOk_empty none) (fits _ 0) _ _ yes⟩

theorem not_round_le : ¬ Labels.Ordered old (either.ssubst (Labels.edge writeParam)) (writeParam.ssubst back) :=
  fun sq => not_loop_le (Flush.backward addr rhs updates (idEq _ old).left either_valid back_valid retains sq)

end
end SSA.Designated.SC.Std.Flush.Choice.Proofs
