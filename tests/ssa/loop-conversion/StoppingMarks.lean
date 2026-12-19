module

import Silmaril.SSA.LoopConversion.SilentTransfer.Stopping.RA.Thms
import Silmaril.SSA.LoopConversion.SilentTransfer.Stopping.Forks.Thms
import all tests.ssa.«loop-conversion».Stopping

/-! Marked feedback in Neel Krishnaswami's standard pool. See
[the notice](../../../NOTICES/KrishnaswamiSSA/README.md) and
[the guide](../../../docs/ssa/ssa-v2/comparisons/loop-stopping.md). -/

namespace SSA.Designated.SC.Std.PrivateStore.Repeated.Stopping

open Designated.Ref SSA.Std LoopConversion Nom SepAlg Pool Machine SilentTransfer
open RunEffects.Judgment
open scoped ProdAlg
noncomputable section

local instance : SepAlg (Tok ℕ (thr ℕ).Fml) := (inferInstance : NomSepAlg ℕ (Tok ℕ (thr ℕ).Fml)).toSepAlg
local instance : SepAlg (Part ℕ (Heap ℕ) (thr ℕ).Fml) :=
  (inferInstance : NomSepAlg ℕ (Part ℕ (Heap ℕ) (thr ℕ).Fml)).toSepAlg

private def clock : Pool.Env ℕ (Heap ℕ) (thr ℕ).Fml Result where
  Q := ℕ
  part _ := emp
  move n B N l b m := B = ∅ ∧ N = ∅ ∧ l = .quiet ∧ b = true ∧ m = n + 1

local instance : MulAction (FinPerm ℕ) clock.Q where
  smul _ n := n
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private theorem named (D : Finset ℕ) : clock.Named D where
  part π _ _ := (NomSepAlg.smul_emp π).symm
  move := by
    rintro π _ _ _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, succ⟩
    exact ⟨Finset.map_empty _, Finset.map_empty _, MvLbl.smul_quiet _, rfl, succ⟩
  known := by rintro _ _ _ _ _ _ ⟨rfl, rfl, _⟩; exact subset_rfl
  made := by
    rintro _ _ _ _ _ _ _ _ _ ⟨_, _, rfl, _⟩
    exact ⟨fun _ _ => rfl, fun π _ => MvLbl.smul_quiet π⟩
  fresh := by rintro _ _ _ _ _ _ ⟨_, _, rfl, _⟩; exact Finset.empty_subset _


private abbrev clockSys := sys (model ℕ).Mt (thr ℕ).sem clock
private abbrev U0 := names 1
private abbrev atBatch (m : ℕ) := Detached.init (batchCode m 1)
private abbrev inv (V : Finset ℕ) : Set (Entry ℕ key) :=
  {z | z ∈ postD J () Obs.none ∧ supp z.2 ⊆ V}

private theorem startClock : Start clock U0 Tbl.nil 3 memory none (0 : ℕ) :=
  ⟨named _, (start (X := Result) 1).id, (start (X := Result) 1).tbl, owns 1,
    fun _ h => (nomatch h), fun _ _ => rfl⟩

private theorem safeBatch (m : ℕ) :
    (model ℕ).Mt.SafeDRev (thr ℕ).sem (fun _ => Set.univ) (fun _ => ∅) U0 (batchCode m 1) memory := by
  have hs := input 1
  have sup := src.funSupports_den ()
  have safe : ∀ D x p, supp (() : (model ℕ).env []) ⊆ D →
      Supports (↑D : Set ℕ) (Tree.ret x : (thr ℕ).Tr (ℕ × ℕ)) → (x, p) ∈ inv D →
        (model ℕ).Mt.SafeDRev (thr ℕ).sem (fun V => sumPost Set.univ (inv V))
          (fun _ => ∅) D (src.den () x) p := by
    rintro D x p hg hx ⟨⟨O, hm⟩, hp⟩
    have v := (typed () x (p, Obs.none.set O) hm D (Finset.union_subset hg (SSA.Ref.supp_of_supports_ret hx)) hp).names
      equivariantD16 Heap.w1 hg hp
    rw [postD_set] at v
    exact v.conseq (by rintro _ ⟨_ | _, _⟩ hy; exact trivial; exact hy) (fun _ => subset_rfl)
  have v := safeD_roundsRev sup safe m (Finset.subset_union_left.trans hs)
    (SSA.Ref.supports_ret_of (Finset.subset_union_right.trans hs)) (show ((0, 1), memory) ∈ inv U0 from ⟨admitted 1, owns 1⟩)
  exact v.conseq (fun _ => Set.subset_univ _) (fun _ => subset_rfl)

private theorem internal {u v} (s : (system Result).SReach u v) (n : ℕ) :
    clockSys.SReach (u.1, u.2.1, n) (v.1, v.2.1, n) := by
  induction s with
  | refl => exact .refl
  | tail _ step ih =>
    cases step with
    | mk fit move disj => exact ih.tail (.mk fit move disj)

private theorem tick {σ : State Result} (fit : Fits (thr ℕ).sem σ emp) (D : Finset ℕ) (n : ℕ) :
    ∃ U, clockSys.move (D, σ, n) true (U, σ, n + 1) := by
  obtain ⟨z, f⟩ := fit
  exact ⟨_, .mk f ⟨rfl, rfl, rfl, rfl, rfl⟩ (.quiet rfl) ⟨_, f⟩ (Finset.disjoint_empty_left _)⟩

private theorem marks {σ : State Result} (fit : Fits (thr ℕ).sem σ emp) (D : Finset ℕ) (n : ℕ) :
    clockSys.Inf (D, σ, n) := by
  refine ⟨fun u => ∃ U, ∃ k : ℕ, u = (U, σ, k), ⟨D, n, rfl⟩, ?_⟩
  rintro _ ⟨U, k, rfl⟩
  obtain ⟨V, go⟩ := tick fit U k
  exact ⟨_, _, .refl _, go, _, _, rfl⟩

private theorem markedCut (n : ℕ) : ∃ m > n, ∃ V σ a b g W U τ,
    clockSys.SReach (U0, atBatch m, (0 : ℕ)) (V, σ, (0 : ℕ)) ∧ clockSys.move (V, σ, (0 : ℕ)) true (W, σ, (1 : ℕ)) ∧
    σ.pool.dom.card = 2*m ∧ σ.out.val 3 = some (.inr (0, b), g) ∧ a ∈ σ.pool.dom ∧ σ.th.val a = some (f 0, .running) ∧
    clockSys.Inf (W, σ, (1 : ℕ)) ∧ clockSys.SReach (W, σ, (1 : ℕ)) (U, τ, (1 : ℕ)) ∧
    τ.out = σ.out ∧ τ.pool.dom = ∅ ∧ clockSys.Inf (U, τ, (1 : ℕ)) := by
  obtain ⟨m, large, ends⟩ := workers () Obs.none clock _ _ _ _ _ _ _ (input 1)
    (admitted 1) startClock ⟨_, fitsAt_one (join_emp _)⟩ (n + 1)
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (lt_of_lt_of_le (Nat.zero_lt_succ n) large))
  obtain ⟨V, σ, a, b, g, steps, out, count, here, attached⟩ := withPeers i
  have advance := internal steps 0
  have good := good_one_of_safeDRev (safeBatch (i+1)) subset_rfl (stopOk_empty (sem := (thr ℕ).sem) none)
    (show Fits (thr ℕ).sem (atBatch (i+1)) emp from ⟨_, fitsAt_one (join_emp _)⟩)
  have fit := (GoodRev.reach advance.reach good).fits
  obtain ⟨W, go⟩ := tick fit V 0
  have goAll := advance.reach.trans (.move go)
  have inf := marks fit W 1
  have kn := Known.reach Heap.w1 goAll (startClock.known (safeBatch (i+1)).supports)
  have gd := GoodRev.reach goAll good
  obtain ⟨U, τ, done, same, none, more⟩ := finish_workers (E := clock) (q := (1 : ℕ)) (D := W) (σ := σ)
    (ends _ _ _ _ _ goAll out) kn gd inf
  exact ⟨_, large, _, _, _, _, _, _, _, _, advance, go, count, out, here, attached, inf, done, same, none, more⟩

-- A child that never reaches stop. This bounds the finishing argument,
-- without comparing the two loops of an unrestricted square.
private def foreverStep (_ : Unit) : (thr ℕ).Tr (Result ⊕ Unit) :=
  Tree.node ⟨.inl F.ch.kind, F.ch.arg⟩ (fun _ => Tree.ret (.inr ()))
private abbrev forever : Code := Tree.dagger foreverStep ()

private theorem unfolds :
    forever = Tree.node ⟨.inl F.ch.kind, F.ch.arg⟩ (fun _ => forever) := by
  conv_lhs => rw [forever, Tree.dagger_fix, foreverStep, Tree.bind_node]
  exact congrArg _ (funext fun _ => Tree.ret_bind ..)

private theorem supported : FunSupports (↑(∅ : Finset ℕ) : Set ℕ) foreverStep := by
  intro π fix u
  have hs : Supports (↑(∅ : Finset ℕ) : Set ℕ) (foreverStep u) := by
    have eq : Tree.bind (Tree.thrF (Tree.op F.ch)) (fun _ => Tree.ret (.inr ())) = foreverStep u := F.thrF_op_bind _
    rw [← eq]
    exact F.supports_thrF_bind (fun π _ _ => Tree.smul_ret π _)
  exact hs π fix

private theorem safeLoop (D : Finset ℕ) (Qr : Finset ℕ → Set (Result × P)) (Sp : Finset ℕ → Set P) :
    (model ℕ).Mt.SafeDRev (thr ℕ).sem Qr Sp D forever emp := by
  apply SafeDRev.dagger (J := fun _ => Set.univ) supported _ (Finset.empty_subset D)
    (show Supports (↑D : Set ℕ) (Tree.ret () : (thr ℕ).Tr Unit) from fun π _ => Tree.smul_ret π _) trivial
  intro V u p sub _ _
  apply safeD_baseRev (supported.apply_of (x := u) sub (fun _ _ => rfl))
  intro g w j
  refine ⟨by rw [F.step_eq]; exact Option.some_ne_none _, ?_⟩
  rintro B b w' ⟨_, step, mem, hb, _⟩ _
  obtain ⟨rfl, rfl, _⟩ := F.mem_inv step mem hb
  exact ⟨_, j, safeD_retRev (fun π _ => Tree.smul_ret π _) trivial⟩

private theorem noRet : Tree.NoRet forever := by
  refine Tree.NoRet.coind (forever = ·) ?_ rfl
  rintro _ rfl
  constructor
  · intro x eq; exact Tree.ret_ne_node _ _ _ (eq.symm.trans unfolds)
  intro a κ eq r
  have node := unfolds.symm.trans eq
  obtain rfl := Tree.node_act_inj node
  obtain rfl := Tree.node_inj node
  rfl

private abbrev retPair (i : ℕ) : Code := Tree.ret (.inr (i, i))
private abbrev spawnLoop (x : ℕ) : Code :=
  Tree.node ⟨.inr .fork, (f x, f x)⟩ (Sum.elim (fun _ => retPair x) (fun _ => forever))
private def round (x : ℕ × ℕ) : Code :=
  if x.1 = x.2 then retPair x.1 else spawnLoop x.1

private theorem shape (n : ℕ) : Tree.rounds round (n + 1) (0, 1) = spawnLoop 0 := by
  have later (j : ℕ) : Tree.rounds round j (0, 0) = retPair 0 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Tree.rounds_succ]
      exact (Tree.ret_bind ..).trans ih
  rw [Tree.rounds_succ]
  change Tree.bind (spawnLoop 0) _ = _
  erw [spawnLoop, Tree.bind_node]
  refine congrArg _ (funext ?_)
  rintro (a | _)
  · exact (Tree.ret_bind ..).trans (later n)
  exact (noRet.bind_eq _ Tree.ret).trans (Tree.bind_ret _)

private theorem childStops (x : ℕ × ℕ) : Tree.ChildStops (round x) := by
  unfold round
  split
  · exact Tree.childStops_ret _
  exact Tree.childStops_fork (fun _ => Tree.childStops_ret _) noRet

private theorem forkSafe :
    (model ℕ).Mt.SafeDRev (thr ℕ).sem (fun _ => Set.univ) (fun _ => ∅) U0 (spawnLoop 0) memory := by
  have hs : Supports (↑U0 : Set ℕ) (spawnLoop 0) := by
    intro π fix
    have h₀ := fix 0 (by simp [U0, names])
    have hf : π • f 0 = f 0 := rfl
    have hh : π • forever = forever := supported.dagger.apply_of (Finset.empty_subset U0) (fun _ _ => rfl) π fix
    have pair : π • (f 0, f 0) = (f 0, f 0) := congrArg₂ Prod.mk hf hf
    unfold spawnLoop
    erw [Tree.smul_node_mk, pair]
    refine congrArg _ (funext ?_)
    rintro (z | _)
    · change π • retPair 0 = retPair 0
      rw [retPair, Tree.smul_ret]
      change Tree.ret (Sum.inr (π 0, π 0)) = _
      rw [h₀]
    exact hh
  apply safeD_forkRev hs (thr_precise _) (show emp ∈ (thr ℕ).sem (f 0) from rfl) (join_comm (join_emp _))
  intro i _
  refine ⟨safeLoop _ _ _, fun _ _ => ?_⟩
  have h := Tree.supports_node_sub hs (Sum.inl i)
  erw [supp_inl, Nom.supp_name] at h
  rw [Finset.union_singleton] at h
  exact safeD_retRev h trivial

private abbrev baseState := Detached.init (spawnLoop 0)
private abbrev spawned := ((((baseState.setThr 4 forever emp).withTbl (Tbl.nil.thIns 4 (f 0, .running))).setThr 3
  (retPair 0) (owned memory 4)).setTok 4 (f 0))
private abbrev posted := (spawned.dropThr 3).putOut 3 (.inr (0, 0)) (owned memory 4)

private theorem posts : ∃ V, clockSys.SReach (U0, baseState, (0 : ℕ)) (V, posted, (0 : ℕ)) := by
  have hz : FitsAt (thr ℕ).sem baseState emp memory := fitsAt_one (join_emp _)
  have fresh : Disjoint {4} (U0 ∪ supp memory.1) := by
    rw [Heap.supp_single, Val.supp_num]
    simp [U0, names]
  have fork : Pool.Step (model ℕ).Mt (thr ℕ).sem baseState emp 3 {4} {4} spawned :=
    .fork (FMap.val_single_self ..) (thr_precise _) rfl (join_comm (join_emp _))
      (show 4 ∉ ({3} : Finset ℕ) by simp) (Finset.notMem_empty _)
      (.fork 4 (f 0) rfl (join_hdl_of_not_mem _ (Finset.notMem_empty _))) hz.prod (Finset.notMem_empty _)
  obtain ⟨_, fit⟩ := fork.fits ⟨_, hz⟩
  have post : Pool.Step (model ℕ).Mt (thr ℕ).sem spawned emp 3 ∅ ∅ posted := .ret (FMap.val_insert_self ..)
  exact ⟨_, (Relation.ReflTransGen.single (r := clockSys.step)
    (EStep.mk (D := U0) (q := (0 : ℕ)) (part := clock.part) hz fork fresh)).tail
      (.mk fit post (Finset.disjoint_empty_left _))⟩

private def alone (σ : Config) := σ.pool.dom = {4} ∧ ∃ p, σ.pool.val 4 = some (forever, p)

private theorem stillLive : alone posted := by
  refine ⟨?_, emp, ?_⟩
  · change (insert 3 (insert 4 ({3} : Finset ℕ))).erase 3 = {4}
    ext; simp; omega
  have ne : 4 ≠ 3 := by decide
  exact (FMap.val_erase_of_ne _ ne).trans ((FMap.val_insert_of_ne _ ne _).trans (FMap.val_insert_self ..))

private theorem stays {u v} (h : clockSys.Reach u v) (first : alone u.2.1) : alone v.2.1 := by
  induction h with
  | refl => exact first
  | tail _ tr ih =>
    rcases tr with go | ⟨_, mv⟩
    · cases go with
      | @mk D σ σ' _ t B N z fit st dis =>
        obtain ⟨dom, p, here⟩ := ih
        have ht := st.mem_pool
        rw [dom, Finset.mem_singleton] at ht
        subst t
        rw [unfolds] at here
        obtain ⟨_, _, _, _, w, _, _, _, _, _, eq⟩ := st.base_inv here
        subst σ'
        refine ⟨?_, (w, p.2), FMap.val_insert_self ..⟩
        change insert 4 σ.pool.dom = {4}
        rw [dom, Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]
    · cases mv with
      | mk _ _ m _ _ => cases m <;> exact ih

private theorem enabled (U : Finset ℕ) (σ : Config) (n : ℕ) (fit : Fits (thr ℕ).sem σ emp) (h : alone σ) :
    ∃ V, clockSys.step (U, σ, n) (V, σ, n) := by
  obtain ⟨z, hz⟩ := fit
  obtain ⟨_, p, ht⟩ := h
  obtain ⟨_, rest, j⟩ := Cfg.take_thr hz.prod ht
  have same := Cfg.setThr_self ht
  rw [unfolds] at ht
  have act : (model ℕ).Mt.ActStep F.ch z.1 ∅ F.l z.1 :=
    ⟨_, F.step_eq _, .inl rfl, Finset.empty_subset _, Finset.disjoint_empty_left _⟩
  have st : Pool.Step (model ℕ).Mt (thr ℕ).sem σ emp 4 ∅ (supp z.1 ∪ supp (F.l, z.1))
      (σ.setThr 4 forever p) := .base ht rest j act j.1
  rw [same] at st
  exact ⟨_, .mk hz st (Finset.disjoint_empty_left _)⟩

private theorem counterexample (m : ℕ) : ∃ V W,
    clockSys.SReach (U0, Detached.init (Tree.rounds round (m+1) (0, 1)), (0 : ℕ)) (V, posted, (0 : ℕ)) ∧
    clockSys.move (V, posted, (0 : ℕ)) true (W, posted, (1 : ℕ)) ∧
    posted.out.val 3 = some (.inr (0, 0), owned memory 4) ∧ Known clock W posted (1 : ℕ) ∧
    GoodRev (model ℕ).Mt (thr ℕ).sem W posted emp ∧ clockSys.Inf (W, posted, (1 : ℕ)) ∧
    ∀ U σ (n : ℕ), clockSys.Reach (W, posted, (1 : ℕ)) (U, σ, n) →
      σ.pool.dom = {4} ∧ ∃ Z, clockSys.step (U, σ, n) (Z, σ, n) := by
  rw [shape]
  obtain ⟨V, path⟩ := posts
  have h := good_one_of_safeDRev forkSafe subset_rfl (stopOk_empty (sem := (thr ℕ).sem) none)
    (show Fits (thr ℕ).sem baseState emp from ⟨_, fitsAt_one (join_emp _)⟩)
  have fit := (GoodRev.reach path.reach h).fits
  obtain ⟨W, mark⟩ := tick fit V 0
  have via := path.reach.trans (.move mark)
  have inf : clockSys.Inf (W, posted, (1 : ℕ)) := by
    refine ⟨fun u => ∃ U, ∃ n : ℕ, u = (U, posted, n), ⟨W, 1, rfl⟩, ?_⟩
    rintro _ ⟨U, n, rfl⟩
    obtain ⟨Z, go⟩ := enabled U posted n fit stillLive
    obtain ⟨_, step⟩ := tick fit Z n
    exact ⟨_, _, .step go, step, _, _, rfl⟩
  refine ⟨V, W, path, mark, FMap.val_insert_self .., Known.reach Heap.w1 via (startClock.known forkSafe.supports),
    GoodRev.reach via h, inf, ?_⟩
  intro U σ n run
  have al := stays run stillLive
  exact ⟨al.1, enabled _ _ _ (fits_reach run fit) al⟩

private theorem failsStopping :
    ¬ StoppingBatches (supp (𝔸 := ℕ) (() : (model ℕ).env [])) (postD J () Obs.none) round := by
  intro h
  obtain ⟨m, pos, ends⟩ := h clock _ _ _ _ _ _ _ (input 1) (admitted 1) startClock ⟨_, fitsAt_one (join_emp _)⟩ 1
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  obtain ⟨_, _, pre, mark, out, kn, gd, inf, stuck⟩ := counterexample i
  obtain ⟨U, τ, path, _, empty, _⟩ :=
    finish_workers (ends _ _ _ _ _ (pre.reach.trans (.move mark)) out) kn gd inf
  have remains := (stuck U τ 1 path.reach).1
  rw [empty] at remains
  simp at remains

end
end SSA.Designated.SC.Std.PrivateStore.Repeated.Stopping
