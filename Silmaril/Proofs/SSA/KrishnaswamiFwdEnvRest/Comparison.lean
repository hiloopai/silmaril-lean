module

public import Silmaril.SSA.KrishnaswamiFwdEnvRest.Comparison.Defs
import Silmaril.SSA.KrishnaswamiFwdEnvRest.Thread.PoolLazyFwdEnvOld.Thms
import Silmaril.SSA.KrishnaswamiFwdEnvRest.Thread.PoolLazyFwdThrForkA.Thms

/-! Independent formalization of Neel Krishnaswami's fork example at aadc952f
against the historical forward relation at f0941925. See
`docs/ssa/ssa-v2/krishnaswami-fwd-env-rest.md` and `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Vf0941925.SC.Pool.OldMake

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open scoped Pointwise ProdAlg

noncomputable section

attribute [local instance] unitWorld unitSep partSep tokSep

namespace Proofs

theorem oneFit (t : ℕ) (c : T) : FitsAt sem (one t c) emp emp where
  prod := by
    apply SSA.V35c1ddb8.BigJoin.of_all_emp
    intro i _
    cases i with
    | thr a =>
      by_cases h : a = t <;> simp [one, Cfg.one, Cfg.part, h]
    | tok a => exact Cfg.part_tok_none rfl
    | _ => rfl
  agree := by constructor <;> intros <;> first | rfl | contradiction
  good := by constructor <;> intros <;> contradiction
  out := Finset.disjoint_empty_right _

private theorem fixedTree (π : FinPerm ℕ) : π • tree = tree := by
  refine (Tree.smul_node_mk (S := thrSigF ℕ Unit S) π (.inr .fork) ((), ()) (fun _ => (⊥ : T))).trans ?_
  simp only [Tree.smul_bot]
  rfl

theorem oneSupp (t : ℕ) (c : T) (hc : ∀ π : FinPerm ℕ, π • c = c)
    {s : Finset ℕ} (ht : t ∈ s) : Supports (↑s : Set ℕ) (one t c) := by
  intro π hπ
  unfold one
  rw [Cfg.smul_one, Tbl.smul_nil, hπ t ht, hc, NomSepAlg.smul_emp]
  rfl

private theorem beforeSupp : Supports (↑({0} : Finset ℕ) : Set ℕ) before :=
  oneSupp 0 tree fixedTree (Finset.mem_singleton_self 0)

private theorem rdSupp : Supports (↑D : Set ℕ) rd :=
  oneSupp 1 ⊥ Tree.smul_bot (by simp [D])

theorem empSupp {s : Finset ℕ} : Supports (↑s : Set ℕ) (emp : P) :=
  fun π _ => NomSepAlg.smul_emp π

private theorem parent : before.pool.val 0 = some (tree, emp) := FMap.val_single_self _ _

private theorem fresh {a : ℕ} (ha : a ≠ 0) : a ∉ before.pool.dom := by simpa [before, one, Cfg.one] using ha

private theorem forkStep {a : ℕ} (ha : a ≠ 0) : Step M sem before emp 0 {a} {a} (after a) :=
  Step.fork (pc := emp) (pp := emp) (a := a) parent
    (fun _ _ _ ha hb _ _ => ha.trans hb.symm) rfl (join_emp _) (fresh ha)
    (Finset.notMem_empty _) (TAct.fork a () rfl (join_comm (join_emp _)))
    (oneFit 0 tree).prod (Finset.notMem_empty _)

private theorem back : BackHyp M sem E id own ∅ where
  w1 h g w _ := by
    cases h; cases g; cases w
    exact (Finset.union_self _).symm
  pers a := Empty.elim a.kind
  loc a := Empty.elim a.kind
  noInv a := Empty.elim a.kind
  equiv _ a := Empty.elim a.kind
  semEq π _ p hp := by
    change p = emp at hp
    subst p
    exact NomSepAlg.smul_emp π
  fzEq _ _ := rfl
  valSwap _ _ _ _ _ _ := ⟨(), trivial⟩
  ownEq _ _ := (Finset.map_empty _).symm
  ownSupp _ := Finset.empty_subset _
  ownSub _ _ _ _ := Finset.empty_subset _
  ownJoin _ _ _ _ := Finset.empty_subset _
  ownAct a := Empty.elim a.kind
  tokNamed _ p hp := by
    change p = emp at hp
    subst p
    change supp (𝔸 := ℕ) (emp : Tok ℕ Unit) ⊆ _
    rw [NomSepAlg.supp_emp]
    exact Finset.empty_subset _
  tokSame _ _ _ hp hq := congrArg SSA.SC.Pool.tk (hp.trans hq.symm)
  named := Env.quiet_named _

private theorem libNamed : (SSA.SC.Pool.Env.liberal M sem E F).Named ∅ :=
  SSA.SC.Pool.Env.Named.liberal back.w1 back.pers back.equiv back.noInv back.semEq back.named
    (fun _ _ _ _ => trivial)

private theorem lazyNamed : lazyEnv.Named D := by
  refine SSA.Pool.Env.Named.mono (E := lazyEnv) ?_ (Finset.empty_subset D)
  apply SSA.Ve2a996fe.SC.Pool.Env.Named.lazy back.w1 back.pers back.equiv back.noInv back.semEq
  · intro π _ _ _ u hu
    change u = ⊥ at hu
    subst u
    exact Tree.smul_bot π
  · exact libNamed
  · exact fun _ _ _ _ => trivial
  · exact fun _ _ _ => rfl

private theorem oldSupp (V : Finset ℕ) (hV : V ⊆ D) :
    Supports (↑D : Set ℕ) (⟨before, emp, (emp : P), V, ∅⟩ : L) :=
  LibSt.supports_iff.2
    ⟨oneSupp 0 tree fixedTree (by simp [D]), empSupp, empSupp, hV, Finset.empty_subset _⟩

theorem hyp : FwdHyp M sem E id own ∅ Rs F id d Jr where
  back := back
  tight _ _ _ _ _ _ h := False.elim h
  fEq _ _ _ _ := trivial
  tEq _ _ _ := rfl
  dEq π _ _ := (Tree.smul_bot π).symm
  jEq _ _ _ _ _ := trivial
  res _ _ π _ _ := Tree.smul_bot π

private theorem realNamed : realEnv.Named D :=
  (Env.Named.resume back.w1 back.pers back.equiv back.noInv back.semEq
    (sd := ∅) (fun π _ _ => Tree.smul_bot π) (Finset.empty_subset _) libNamed
    (fun _ _ _ _ => trivial)).mono (Finset.empty_subset _)

private theorem restSupp : Supports (↑D : Set ℕ) rest := fun π _ => cfg0_smul π

private theorem lazyKnown {o : L} (ho : Supports (↑D : Set ℕ) o) :
    Known lazyEnv D rd (.inl (start o)) := by
  have hx : Supports (↑D : Set ℕ) (start o) :=
    LzSt.supports_iff.2
      ⟨restSupp, empSupp, ho, Finset.empty_subset _, Finset.empty_subset _,
        fun _ h => (List.not_mem_nil h).elim, Finset.Subset.refl _, empSupp⟩
  exact ⟨lazyNamed, rdSupp, fun π hπ => congrArg Sum.inl (hx π hπ)⟩

private theorem oldKnown : Supports (↑D : Set ℕ) old := oldSupp {1} (by simp [D])

private theorem realKnown : Known realEnv D rd (q old) :=
  ⟨realNamed, rdSupp, supports_pair restSupp (supports_pair empSupp oldKnown)⟩

private theorem preStart : PreStart M sem E ∅ Rs F D rd emp (LibSt.noFree old) D where
  known := lazyKnown (oldSupp ∅ (Finset.empty_subset _))
  seen := ⟨Finset.Subset.refl _, Finset.empty_subset _, oldSupp ∅ (Finset.empty_subset _), empSupp⟩
  libProd := (oneFit 0 tree).prod
  conf := ⟨D, rdSupp, Finset.disjoint_empty_right _⟩
  libConf := ⟨{0}, beforeSupp, empSupp, Finset.disjoint_empty_right _⟩
  outThr := Finset.disjoint_empty_left _
  libThr := by
    change Disjoint ({0} : Finset ℕ) {1}
    simp
  libTok := Finset.disjoint_empty_left _
  libPrivThr := Finset.disjoint_empty_left _
  libOld := ⟨Finset.union_subset (Finset.empty_subset _) (Finset.empty_subset _),
    Finset.disjoint_empty_right _⟩
  tkFree := Finset.disjoint_empty_right _
  gFree := Finset.disjoint_empty_right _
  oldTok _ _ := Finset.disjoint_empty_right _

private theorem roundId : RoundPool id rd rd where
  pool t := by
    cases rd.pool.val t with
    | none => rfl
    | some a => exact congrArg (fun c => some (c, a.2)) (Tree.bind_ret a.1).symm
  out _ := rfl
  tok := rfl
  rest := rfl

theorem related :
    SSA.V0ec8184a.SC.Pool.FwdAt M sem E own ∅ Rs F id d 1 [] ⟨∅⟩ (start old) (D, rd, q old) lazyStart := by
  apply SSA.V0ec8184a.SC.Pool.fwdAt_start_at
  · exact fun _ _ => rfl
  · exact ⟨D, Finset.Subset.refl _, rdSupp, realKnown.state, fun _ h => h⟩
  · exact Finset.empty_subset _
  · exact (one_smul _ _).symm
  · rw [one_smul]
    exact roundId
  · rw [one_smul]
  · exact (stripTok_empty _).symm
  · exact preStart
  · exact one_smul _ _
  · exact ⟨{0}, beforeSupp, empSupp, by change Disjoint ({0} : Finset ℕ) {1}; simp⟩
  · rw [tkn_emp]
    exact Finset.disjoint_empty_left _
  · exact Finset.disjoint_empty_left _
  · exact lazyKnown oldKnown
  · exact realKnown
  · exact ⟨emp, oneFit 1 ⊥⟩
  · exact ⟨emp, oneFit 1 ⊥⟩

private theorem prodAfter {a : ℕ} (ha : a ≠ 0) :
    BigJoin ((after a).part emp) (after a).slots (whole a) :=
  ftf_fork_prod (oneFit 0 tree).prod parent (join_emp _) (fresh ha) rfl
    (join_comm (join_emp _)) (Finset.notMem_empty _) (Finset.notMem_empty _)

private theorem oldStep {a : ℕ} (ha : a ≠ 0) :
    SSA.SC.Pool.LbThr M sem E old ({a} \ {1}) {a} .quiet (newOld a) :=
  SSA.SC.Pool.LbThr.own (forkStep ha) (fun k => Empty.elim k)
    ⟨{0}, beforeSupp, empSupp, Finset.disjoint_left.2 fun _ h h' =>
      ha ((Finset.mem_singleton.1 (Finset.mem_inter.1 h).1).symm.trans
        (Finset.mem_singleton.1 h'))⟩ (prodAfter ha)

private theorem shownAfter (a : ℕ) : (SSA.SC.Pool.Env.liberal M sem E F).part (newOld a) = emp :=
  (ftf_strip_fork (z := (emp : P)) (P := ∅) (by rw [tkn_emp]; exact Finset.notMem_empty _)).trans
    (stripTok_empty _)

theorem realMove {a : ℕ} (ha : a ≠ 0) :
    BsEnv sem (SSA.SC.Pool.Env.liberal M sem E F) (q old) ({a} \ {1}) {a} .quiet true (q (newOld a)) := by
  refine BsEnv.env (Or.inl ⟨oldStep ha, fun _ => trivial⟩) (fun _ h => by cases h) ?_ ?_
  · rw [shownAfter, show (SSA.SC.Pool.Env.liberal M sem E F).part old = emp from stripTok_empty _]
    rfl
  · rw [shownAfter]
    exact bigJoin_cfg0 _

theorem freshTarget :
    SSA.V0ec8184a.SC.Pool.FwdMoveTo M sem E own ∅ Rs F id d 1 D true
      (D ∪ {2} ∪ supp (𝔸 := ℕ) (emp : P).1, rd, q (newOld 2)) lazyStart := by
  have h : 2 ≠ 0 := by decide
  refine feo_start E id own ∅ Rs F id d Jr hyp 1 [] ⟨∅⟩ (start old) D rd rd
    (q old) (q (newOld 2)) ({2} \ {1}) {2} .quiet .quiet emp lazyStart true
    related (oneFit 1 ⊥) .quiet (realMove h) rfl (oldStep h) (fun _ => trivial)
    (.quiet rfl) ⟨emp, oneFit 1 ⊥⟩ ?_ (Finset.disjoint_empty_left _) rfl ?_
  · change Disjoint _ (D ∪ supp (𝔸 := ℕ) (emp : Unit))
    rw [NomSepAlg.supp_emp, Finset.union_empty]
    decide
  · change ({1} \ {2} : Finset ℕ) = {1}
    decide

theorem noTarget (D' : Finset ℕ) :
    ¬ SSA.V0ec8184a.SC.Pool.FwdMoveTo M sem E own ∅ Rs F id d 1 D true (D', rd, q (newOld 1)) lazyStart := by
  rintro ⟨θ, pre, gh, x, s, l, _, _, _, h⟩
  rcases h.phase with ⟨_, g, sn, _, _, hp⟩ | ⟨hne, _⟩
  · have oldId : θ 1 ∈ (LibSt.noFree x.env).pool.pool.dom := by
      rw [h.env]
      change θ 1 ∈ (θ • (after 1).pool).dom
      apply FMap.mem_smul_dom.2
      change 1 ∈ insert 0 (insert 1 before.pool.dom)
      simp
    have hrd : rd.pool.val 1 = some (⊥, emp) := FMap.val_single_self _ _
    have he := h.round.pool (θ 1)
    change l.2.1.pool.val (θ 1) = ((θ • rd.pool).val (θ 1)).map _ at he
    rw [FMap.smul_val_of_some θ hrd, Option.map_some] at he
    exact Finset.disjoint_left.1 hp.libThr oldId (FMap.mem_dom_of_eq_some he)
  · exact hne rfl

theorem oldMake_false : ¬ FwdEnvOldMakeOk M sem E id own ∅ Rs F id d Jr := by
  intro h
  apply noTarget (D ∪ {1} ∪ supp (𝔸 := ℕ) (emp : P).1)
  refine h hyp 1 [] ⟨∅⟩ (start old) D rd rd (q old) (q (newOld 1)) ({1} \ {1}) {1} .quiet .quiet
    emp lazyStart true related (oneFit 1 ⊥) .quiet (realMove (by decide)) rfl (oldStep (by decide)) (fun _ => trivial)
    (.quiet rfl) ⟨emp, oneFit 1 ⊥⟩ (by rw [Finset.sdiff_self]; exact Finset.disjoint_empty_left _)
    ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩ (Finset.disjoint_empty_left _)
    (fun _ _ _ _ => trivial) rfl id (fun _ => rfl) ?_
  change ({1} \ {1} : Finset ℕ) ≠ {1}
  simp

end Proofs

end
end SSA.Vf0941925.SC.Pool.OldMake
