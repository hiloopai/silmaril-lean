module

public import Silmaril.Proofs.SSA.CASTimestampCollapse.Allocation

/-! Scheduling an ordinary reader in Neel Krishnaswami's physical RA machine. -/

public section
namespace SSA.CASTimestampCollapse.Proofs.Tests

open Nom RAV CASViewRefinement CASTimestampCollapse.Examples

variable {l a : ℕ} {V : RA.View ℕ} {m : Mem ℕ} {h : Hist ℕ} {i : Thr ℕ}
  {r t : Program}

private theorem reader_fin (l : ℕ) : Tree.FinSupp ℕ (reader l) :=
  Tree.finSupp_node_const _ (Tree.finSupp_ret ())

theorem tree_init (fin : Tree.FinSupp ℕ r) (ht : (St.init r).tree i = some t) :
    i = Thr.main ∧ t = r := by
  have hi := St.mem_threads.mpr ⟨_, ht⟩
  rw [St.threads_init, Finset.mem_singleton] at hi
  subst i
  exact ⟨rfl, Option.some.inj (ht.symm.trans (St.tree_init_main fin))⟩

private theorem fork_step (fin : Tree.FinSupp ℕ (spawn l r)) :
    ∃ a, RPoolStep (Atomic.mach ℕ) (start (spawn l r) V) m {a}
      ((St.init r).addThr a (reader l), (Views.init V).setView (.inl a) V) m := by
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset
    (supp (𝔸 := ℕ) (St.init (spawn l r)) ∪ supp (Views.init V) ∪ supp m)
  simp only [Finset.mem_union, not_or] at ha
  exact ⟨a, .fork (St.tree_init_main fin) ha.1.1 ha.1.2 ha.2⟩

private noncomputable def pair (l a : ℕ) : St ℕ (Atomic.asig ℕ) Unit :=
  (St.init (Tree.ret ())).addThr a (reader l)

private theorem pair_main : (pair l a).tree Thr.main = some (Tree.ret ()) := by
  rw [pair, St.tree_addThr_of_ne (by intro e; cases e)]
  exact St.tree_init_main (Tree.finSupp_ret _)

private theorem child_only {act : (thrSig ℕ (Atomic.asig ℕ)).Act}
    {κ : (thrSig ℕ (Atomic.asig ℕ)).R act → Program}
    (ht : (pair l a).tree i = some (Tree.node act κ)) :
    i = Sum.inl a ∧ Tree.node act κ = reader l := by
  have hi := St.mem_threads.mpr ⟨_, ht⟩
  rw [pair, St.threads_addThr, St.threads_init, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact ⟨rfl, Option.some.inj (ht.symm.trans (St.tree_addThr_self _ _ (reader_fin l)))⟩
  · exact (Tree.ret_ne_node _ _ _ (Option.some.inj (pair_main.symm.trans ht))).elim

private theorem pair_done : ((pair l a).setTree (.inl a) (Tree.ret ())).Done () := by
  have hm : ((pair l a).setTree (.inl a) (Tree.ret ())).tree Thr.main = some (Tree.ret ()) :=
    (St.tree_setTree_of_ne (by intro e; cases e) _).trans pair_main
  refine St.done_iff.mpr ⟨hm, fun i t ht => ?_⟩
  have hi := St.mem_threads.mpr ⟨_, ht⟩
  rw [St.threads_setTree, pair, St.threads_addThr, St.threads_init,
    Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have ha : Sum.inl a ∈ (pair l a).threads := by rw [pair, St.threads_addThr]; exact Finset.mem_insert_self ..
    rw [St.tree_setTree_self ha (Tree.finSupp_ret _)] at ht
    exact Option.some.inj ht ▸ ended_ret ()
  · exact Option.some.inj (hm.symm.trans ht) ▸ ended_ret ()

private theorem done_safe {c : Config ℕ Unit} (done : c.1.Done ()) :
    ¬ RPoolFaults (Atomic.mach ℕ) c m := by
  obtain ⟨σ, v⟩ := c
  have ended := (St.done_iff.mp done).2
  rintro ⟨_, _, reach, fault⟩
  cases reach with
  | refl => cases fault <;> have bad := ended_node_iff.mp (ended _ _ ‹σ.tree _ = _›) <;> cases bad
  | step hs _ => cases hs <;> have bad := ended_node_iff.mp (ended _ _ ‹σ.tree _ = _›) <;> cases bad

private theorem pair_safe {v : Views ℕ} (e : m.val l = some ⟨h⟩)
    (seen : h.lastTs ≤ (v.view (.inl a)).ts l) :
    ¬ RPoolFaults (Atomic.mach ℕ) (pair l a, v) m := by
  rintro ⟨_, _, reach, fault⟩
  cases reach with
  | refl =>
    cases fault
    all_goals
      obtain ⟨rfl, eq⟩ := child_only ‹(pair l a).tree _ = _›
      have kinds := congrArg ActSig.Act.kind (Tree.node_act_inj eq)
      cases kinds
    obtain ⟨rfl, _⟩ := Tree.node_mk_inj eq
    exact ((RAV.step_read e seen).trans_ne (Option.some_ne_none _)) (by assumption)
  | step hs hr =>
    cases hs
    all_goals
      obtain ⟨rfl, eq⟩ := child_only ‹(pair l a).tree _ = _›
      have kinds := congrArg ActSig.Act.kind (Tree.node_act_inj eq)
      cases kinds
    obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj eq
    exact done_safe pair_done ⟨_, _, hr, fault⟩

theorem direct_safe (e : m.val l = some ⟨h⟩) (seen : h.lastTs ≤ V.ts l) :
    ¬ RPoolFaults (Atomic.mach ℕ) (start (direct l) V) m := by
  rintro ⟨_, _, reach, fault⟩
  unfold start at reach
  cases reach with
  | refl =>
    cases fault
    all_goals
      obtain ⟨rfl, eq⟩ := tree_init (direct_fin l) ‹(St.init (direct l)).tree _ = _›
      have kinds := congrArg ActSig.Act.kind (Tree.node_act_inj eq)
      cases kinds
  | step hs hr =>
    cases hs
    all_goals
      obtain ⟨rfl, eq⟩ := tree_init (direct_fin l) ‹(St.init (direct l)).tree _ = _›
      have kinds := congrArg ActSig.Act.kind (Tree.node_act_inj eq)
      cases kinds
    obtain ⟨_, rfl⟩ := Tree.node_mk_inj eq
    exact pair_safe e (by rw [Views.view_setView_self]; exact seen) ⟨_, _, hr, fault⟩

theorem direct_exits (e : m.val l = some ⟨h⟩) (seen : h.lastTs ≤ V.ts l) :
    ∃ B, RPoolExitsV (Atomic.mach ℕ) (start (direct l) V) m B () V m := by
  obtain ⟨a, hs⟩ := fork_step (V := V) (m := m) (direct_fin l)
  let v := (Views.init V).setView (.inl a) V
  have read : (Atomic.mach ℕ).ActStep ⟨.inl .read, (l, v.view (.inl a))⟩ m ∅
      (h.lastVal, V ⊔ h.lastVw) m := by
    rw [show v.view (.inl a) = V from Views.view_setView_self ..]
    exact ⟨_, RAV.step_read e seen, Set.mem_singleton _, Finset.empty_subset _,
      Finset.disjoint_empty_left _⟩
  have ht : (pair l a).tree (.inl a) = some (reader l) := St.tree_addThr_self _ _ (reader_fin l)
  have step := RPoolStep.base ht read (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
  exact ⟨_, .step hs (.step step (.done pair_done))⟩

/-- An initialized child can be left behind when its parent repeats a value. -/
theorem late_fault (l : ℕ) :
    RPoolFaults (Atomic.mach ℕ) (start (late l) (RA.View.pt l 1)) (initial l) := by
  obtain ⟨a, fork⟩ := fork_step (V := RA.View.pt l 1) (m := initial l) (late_fin l)
  let parent : Program := discard l (.num 0) (.num 0) (Tree.ret ())
  let σ := (St.init parent).addThr a (reader l)
  let v := (Views.init (RA.View.pt l 1)).setView (.inl a) (RA.View.pt l 1)
  let n := (initial l).insert l ⟨CASDiscard.history l (.num 0) (.num 0)⟩
  have main : σ.tree Thr.main = some parent := by
    rw [show σ = (St.init parent).addThr a (reader l) from rfl,
      St.tree_addThr_of_ne (by intro e; cases e)]
    exact St.tree_init_main (Tree.finSupp_node_const _ (Tree.finSupp_ret ()))
  have pub : CASOutcomes.Step l (.num 0) (.num 0) (v.view Thr.main) (initial l)
      (.inr .unit) (RA.View.pt l 2) n := CASDiscard.publish (wr_val_self ..)
  have cas : RPoolStep (Atomic.mach ℕ) (σ, v) (initial l) ∅
      (σ.setTree Thr.main (Tree.ret ()), v.setView Thr.main (RA.View.pt l 2)) n :=
    .base main pub (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
  refine ⟨_, _, .step fork (.step cas (.refl ..)), ?_⟩
  have child : (σ.setTree Thr.main (Tree.ret ())).tree (.inl a) = some (reader l) := by
    rw [St.tree_setTree_of_ne (by intro e; cases e)]
    exact St.tree_addThr_self _ _ (reader_fin l)
  refine .base child (RAV.step_read_race (FMap.val_insert_self ..) ?_)
  rw [Views.view_setView_of_ne _ (by intro e; cases e),
    show v.view (.inl a) = RA.View.pt l 1 from Views.view_setView_self .., RA.View.pt_ts_self]
  simp [CASDiscard.history, Hist.lastTs_add]

end SSA.CASTimestampCollapse.Proofs.Tests
