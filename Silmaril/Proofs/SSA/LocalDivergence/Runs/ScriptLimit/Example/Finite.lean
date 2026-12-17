module

public import Silmaril.SSA.LocalDivergence.Runs.ScriptLimit.Example.Defs
import Silmaril.SSA.PoolScripts.Runs.Thms
import all Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.ChildStart
import Silmaril.Proofs.SSA.LocalDivergence.Runs.ScriptLimit.Example.Contrast
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.ChildTrees
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.Facts

/-!
# Two literal replies to a single feedback test

Independent work on **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §4.15 (T5),
`8f748f171b5da6d8445bcfbf3fd90d1a9a075193`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std.ScriptLimit.Example

open Nom SepAlg Pool
open LockBudget (Config Stage Phase observer names run share system table scheduled)
open LockBudget.Child (Live Input invariant source target erase entry)
open scoped Pointwise ProdAlg

attribute [local instance] SplitJoin.nominalFormula SplitJoin.nominalTokens SplitJoin.sepOwned

noncomputable section

namespace Proofs

open LockBudget.Child (launch detach pre)
open LockBudget.Proofs (pair pre_sem extra_eq bind_flip idle_parent project)
open SplitJoin (emptyPost)
open PoolScripts (Script Line Pass Steps Visible)

/-- Open configurations before binding the feedback continuation. -/
private abbrev Result := Unit ⊕ Input Unit
private abbrev again : Result := .inr (.inr ())
private abbrev child (s : Stage) : (thr ℕ).Tr Result := Tree.bind (LockBudget.run s) (fun _ => ⊥)
private abbrev openRoot := target (.inl .extra)
private abbrev first := Cfg.one table 2 openRoot (share false) none
private abbrev own := hdl (Heap ℕ) 3 emptyPost
private abbrev raised :=
  (((first.setThr 3 (child .extra) (share false)).withTbl (table.thIns 3 (emptyPost, .running))).setThr
    2 (detach 3 (Tree.ret again)) own).setTok 3 emptyPost
private abbrev detached := (raised.withTbl (raised.toTbl.thDel 3)).setThr 2 (Tree.ret again) emp
private abbrev pending (s : Stage) := detached.setThr 3 (child s) (share false)
private abbrev posted (s : Stage) := ((pending s).dropThr 2).putOut 2 again emp
private abbrev after (s : Stage) := ((posted s).dropOut 2).dropTok 2
private abbrev peers := (entry .extra).sansD16 2

/-- Binding the root and child recovers the very same pair used by the marked-run test. -/
private theorem closed (s : Stage) :
    PRel (Cont (Tree.go target)) NoRes (pending s) ((pair .extra).ready s) := by
  have child_eq (s : Stage) : Cont (Tree.go target) (child s) (LockBudget.run s) := by
    have eq := LockBudget.Proofs.spawn (fun _ : ℕ => ()) s
    erw [Tree.dagger_fix, LockBudget.Child.parent, LockBudget.Proofs.bind_launch] at eq
    exact (congrFun (Tree.node_inj eq) (Sum.inr PUnit.unit)).symm
  have root : Cont (Tree.go target) (Tree.ret again) (LockBudget.run (.spend 0)) := by
    rw [Cont, again, Tree.go_inr]
    exact (idle_parent _ _).symm
  have back : PRel (Cont (Tree.go target)) NoRes first (entry .extra) :=
    prel_singleD16 table 2 _ _ (Tree.dagger_fix ..)
  have det : Cont (Tree.go target) (detach 3 (Tree.ret again)) (detach 3 (LockBudget.run (.spend 0))) := by
    erw [Cont, detach, detach, Tree.bind_node]
    exact congrArg _ (funext fun _ => root)
  have up := (((back.setThr 3 (child_eq .extra) (share false)).withTbl
    (table.thIns 3 (emptyPost, .running))).setThr 2 det own).setTok 3 emptyPost
  have both := ((up.withTbl (raised.toTbl.thDel 3)).setThr 2 root emp).withTbl table
  have eq : PRel (Cont (Tree.go target)) NoRes ((detached.withTbl table).setThr 3 (child s) (share false))
      ((pair .extra).ready s) := both.setThr 3 (child_eq s) (share false)
  have e : detached.withTbl table = detached := congrArg detached.withTbl LockBudget.Proofs.restore.symm
  rwa [e] at eq

private theorem place (s : Stage) : (pending s).pool.val 2 = some (Tree.ret again, emp) := by
  change (detached.pool.insert 3 _).val 2 = _
  rw [FMap.val_insert_of_ne _ (by decide)]
  exact FMap.val_insert_self _ _ _

private theorem frame : BigJoin (peers.part (share false)) peers.slots (share false) := by
  have eq : peers.slots = {.rest, .env} := by decide
  rw [eq]
  exact BigJoin.insert (by decide) (BigJoin.singleton _ _) (join_comm (join_emp _))

private theorem split (σ : Config) : Split σ σ peers := by
  have th : peers.pool = FMap.empty := by
    apply FMap.ext_val
    funext i
    change ((FMap.single 2 _).erase 2).val i = none
    simp [FMap.single, FMap.erase]
  have tok : peers.tok = FMap.empty := by
    apply FMap.ext_val
    funext i
    change (FMap.empty.erase 2).val i = none
    simp [FMap.erase, FMap.empty]
  refine ⟨rfl, rfl, th.symm ▸ Mix.empty_right _, tok.symm ▸ Mix.empty_right _, ?_, ?_,
    Mix.empty_right _, join_emp _⟩
  · rw [th]
    exact fun i hi => (Finset.notMem_empty i hi).elim
  intro i _
  rw [tok]
  rfl

private abbrev line : Line ℕ (Heap ℕ) (thr ℕ).Fml Result :=
  ⟨∅, ∅, .cont 2 again emp none, none⟩

private abbrev word : Script ℕ (Heap ℕ) (thr ℕ).Fml Result :=
  ⟨fun _ => share false, fun _ => line, (· < 1)⟩

private theorem visible : Visible word names := by
  have g := supports_iff_supp.mpr LockBudget.start.part
  have l : Supports (↑names : Set ℕ) line.label := by
    intro π fix
    erw [MvLbl.smul_cont, fix 2 (by simp [names]), NomSepAlg.smul_emp]
    rfl
  have mono (i : ℕ) : (↑names : Set ℕ) ⊆ ↑(word.seen names (i+1)) :=
    Finset.coe_subset.mpr (word.seen_mono names (Nat.zero_le _))
  exact ⟨g, fun _ _ => subset_rfl, fun _ _ => subset_rfl, fun i _ => g.mono (mono i), fun i _ => l.mono (mono i)⟩

private def test : Query launchSite (Input Unit) :=
  ⟨1, word, visible, .inl ⟨1, fun _ => Iff.rfl⟩, frame⟩

private abbrev D₁ := names ∪ {3}
private abbrev Batch := Cfg ℕ (model ℕ).sig (Heap ℕ) (thr ℕ).Fml Result
private abbrev Walk := Steps (X := Result) (model ℕ).Mt (thr ℕ).sem (share false)
private abbrev Good (D : Finset ℕ) (σ : Batch) :=
  Supports (↑D : Set ℕ) σ ∧ Fits (thr ℕ).sem σ (share false)

private theorem start : Good names first := by
  have st := LockBudget.start
  have initial : Start (word.test names) names table 2 (share false) none (word.atPos names 0) :=
    ⟨visible.named, st.id, st.tbl, st.part, st.tok, PoolScripts.supports_at (i := 0) visible.initial⟩
  have tree : Supports (↑names : Set ℕ) openRoot := fun π fix => LockBudget.Child.square.right π fix _
  exact ⟨(initial.known tree).pool, (prel_singleD16 (Rx := NoRes) (Rt := fun _ _ => True)
    table 2 _ _ trivial).fits_iff.mpr LockBudget.fits⟩

private theorem whole {σ : Batch} {D : Finset ℕ} {z} (sub : names ⊆ D)
    (h : Good D σ) (f : FitsAt (thr ℕ).sem σ (share false) z) : Supports (↑D : Set ℕ) z :=
  Cfg.supports_prod h.1 (supports_iff_supp.mpr (LockBudget.start.part.trans sub)) f.prod

private theorem tick {D : Finset ℕ} {σ ρ : Batch} {i B N}
    (sub : names ⊆ D) (h : Good D σ) (st : Step (model ℕ).Mt (thr ℕ).sem σ (share false) i B N ρ)
    (dis : Disjoint B D) : Walk (D, σ) (D ∪ N, ρ) ∧ Good (D ∪ N) ρ := by
  obtain ⟨z, f⟩ := h.2
  have heap : supp z.1 ⊆ D := supp_subset fun π fix => congrArg Prod.fst (whole sub h f π fix)
  have step := EStep.mk (D := D) (part := id) (q := share false) f st
    (by rwa [Finset.union_eq_left.mpr heap])
  rw [Finset.union_eq_left.mpr (heap.trans Finset.subset_union_left)] at step
  exact ⟨.single step, st.supports Heap.w1 h.1, st.fits h.2⟩

private theorem setup : Walk (names, first) (D₁, detached) ∧ Good D₁ detached := by
  obtain ⟨z, f⟩ := start.2
  have fresh : 3 ∉ z.2.2.2.dom := by
    have sub := supp_subset (t := names) (fun π fix => congrArg (·.2.2.2) (whole subset_rfl start f π fix))
    exact fun h => (by decide : 3 ∉ names) (sub (FMap.dom_subset_supp _ h))
  have fork : Step (model ℕ).Mt (thr ℕ).sem first (share false) 2 {3} {3} raised := by
    have ht : first.pool.val 2 = some (launch (fun _ => Tree.ret again) (child .extra), share false) :=
      FMap.val_single_self _ _
    exact Step.fork ht (_root_.SSA.Std.precise pre) (pre_sem.mpr rfl) (join_emp _) (by decide)
      (Finset.notMem_empty _) (.fork _ _ rfl (join_comm (join_emp _))) f.prod fresh
  obtain ⟨pre, h⟩ := tick subset_rfl start fork (by simp [names])
  have drop : Step (model ℕ).Mt (thr ℕ).sem raised (share false) 2 ∅ ∅ detached := by
    have ht : raised.pool.val 2 = some (detach 3 (Tree.ret again), own) := FMap.val_insert_self _ _ _
    exact Step.detach ht (.detach 3 emptyPost .running (join_comm (join_emp _))
      (fun _ mem => _root_.SSA.Std.Body.mem_sem_emp.mp mem) (FMap.val_insert_self _ _ _) rfl)
  have post := tick Finset.subset_union_left h drop (by simp)
  rw [Finset.union_empty] at post
  exact ⟨pre.trans post.1, post.2⟩

private abbrev stage (b : Bool) : Stage := if b then .serve else .count 0

private theorem choose (b : Bool) :
    Walk (names, first) (D₁, pending (stage b)) ∧ Good D₁ (pending (stage b)) := by
  obtain ⟨path, h⟩ := setup
  obtain ⟨z, f⟩ := h.2
  have ht : detached.pool.val 3 = some (child .extra, share false) := by
    change (((first.pool.insert 3 _).insert 2 _).insert 2 _).val 3 = _
    rw [FMap.val_insert_of_ne _ (by decide), FMap.val_insert_of_ne _ (by decide), FMap.val_insert_self]
  obtain ⟨_, frame, j⟩ := f.prod.take (Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some ht))
  rw [Cfg.part_thr_of ht] at j
  rw [child, extra_eq, bind_flip] at ht
  let s := (model ℕ).flipS
  let v := if b then s.l else s.r
  have act : (model ℕ).Mt.ActStep s.ch z.1 ∅ v z.1 := by
    refine ⟨_, s.step_eq _, ?_, Finset.empty_subset _, by simp⟩
    cases b
    · exact .inr rfl
    · exact .inl rfl
  have heap : supp z.1 ⊆ D₁ :=
    supp_subset fun π fix => congrArg Prod.fst (whole Finset.subset_union_left h f π fix)
  have learnt : supp (𝔸 := ℕ) (v, z.1) ⊆ D₁ := supp_subset fun π fix => by
    exact Prod.ext (by cases b <;> rfl) (congrArg Prod.fst (whole Finset.subset_union_left h f π fix))
  have a := Step.base (sem := (thr ℕ).sem) ht frame j act j.1
  have out : Sum.elim (fun _ => child .serve) (fun _ => child (.count 0)) v = child (stage b) := by cases b <;> rfl
  erw [out] at a
  have st := tick Finset.subset_union_left h a (by simp)
  erw [Finset.union_eq_left.mpr (Finset.union_subset heap learnt)] at st
  exact ⟨path.trans st.1, st.2⟩

/-- Finish the open round, then collect the empty part and projected answer. -/
private theorem play_step (b : Bool) :
    Pass (model ℕ).Mt (thr ℕ).sem (names, first) (share false) line (D₁, after (stage b)) (share false) := by
  obtain ⟨pre, h⟩ := choose b
  let s := stage b
  have st := tick Finset.subset_union_left h (Step.ret (place s)) (by simp)
  rw [Finset.union_empty] at st
  obtain ⟨z, f⟩ := st.2.2
  have res : (posted s).out.val 2 = some (again, emp) := FMap.val_insert_self _ _ _
  have cell : Join (emp : Owned ℕ) ((posted s).tokPart 2) emp := join_emp _
  have mv := Move.cont (sem := (thr ℕ).sem) res cell (join_emp (share false))
  have finish : Fits (thr ℕ).sem (after s) (share false) :=
    ⟨z, Cfg.bigJoin_cont f.prod res cell (join_emp _), f.agree, f.good, f.out.mono_right (Finset.erase_subset _ _)⟩
  have sub : supp z.1 ⊆ D₁ :=
    supp_subset fun π fix => congrArg Prod.fst (whole Finset.subset_union_left st.2 f π fix)
  exact ⟨_, z, pre.trans st.1, f, mv, finish, Finset.disjoint_empty_left _, by
    change D₁ = D₁ ∪ ∅ ∪ supp z.1
    rw [Finset.union_empty, Finset.union_eq_left.mpr sub]⟩

private theorem one_round {X : Type} (u : X → (thr ℕ).Tr (Unit ⊕ X)) (x : X) : Tree.rounds u 1 x = u x := by
  rw [Tree.rounds_succ]
  have h : Sum.elim (fun y => Tree.ret (.inl y)) (Tree.rounds u 0) = Tree.ret :=
    funext fun z => by cases z <;> rfl
  rw [h, Tree.bind_ret]

private def points (b : Bool) : ℕ → Core ℕ Result
  | 0 => (names, first)
  | _+1 => (D₁, after (stage b))

private theorem offered : test.offered source erase := by
  refine ⟨points true, ?_, ?_⟩
  · erw [one_round, project]
    rfl
  intro i hi
  have : i = 0 := Nat.lt_one_iff.mp hi
  subst i
  exact play_step true

private def reply (b : Bool) : Reply test target erase where
  cores := points b
  perms _ := 1
  initial := by erw [one_round]; rfl
  play := by
    refine ⟨rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, fun i hi => ?_⟩
    have : i = 0 := Nat.lt_one_iff.mp hi
    subst i
    have id : line.rename 1 = line := by simp [Line.rename, line]
    change Pass _ _ _ (1 • share false) (line.rename 1) _ (1 • share false)
    rw [id, one_smul]
    exact play_step b
  final := fun _ _ => one_smul ..

private def cut (b : Bool) : Cut (reply b) where
  pos := 0
  side _ := (peers, share false, .wait)
  reading := by
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> exact fun i hi => (Nat.not_lt_zero i hi).elim
  live := Nat.zero_lt_one
  image := .inr ()
  part := emp
  token := none
  result := one_smul (FinPerm ℕ) line.label

private theorem lands (b : Bool) {D : Finset ℕ} (sub : D₁ ⊆ D) :
    Lands test D ((pair .extra).ready (stage b)) := by
  let a := reply b
  let k := cut b
  let s := stage b
  have side : k.peers = (peers, share false, .wait) := one_smul (FinPerm ℕ) _
  refine ⟨a, k, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, sub, ?_⟩
  rw [side]
  have undo : Unret (posted s).out.dom (posted s) (pending s) :=
    (Unret.refl (pending s)).ret (place s) (Finset.notMem_empty _) rfl
  exact ⟨posted s, pending s, _, FMap.val_insert_self _ _ _, rfl, rfl, undo, closed s, split _⟩

theorem shared_query : ∃ w : Query launchSite (Input Unit), ∃ D good bad,
    w.rounds = 1 ∧ (∀ i, w.word.active i ↔ i < 1) ∧ w.offered source erase ∧
    Lands w D good ∧ Lands w D bad ∧ Contrast D good bad := by
  obtain ⟨D, h⟩ := contrast_at
  have id := (Cfg.supports_thr h.goodEntry.known.pool h.goodLive.1).1
  have sub := Finset.union_subset h.goodEntry.base (Finset.singleton_subset_iff.mpr id)
  exact ⟨test, D, _, _, rfl, fun _ => Iff.rfl, offered, lands true sub, lands false sub, h⟩

end Proofs
end
end SSA.Designated.SC.Std.ScriptLimit.Example
