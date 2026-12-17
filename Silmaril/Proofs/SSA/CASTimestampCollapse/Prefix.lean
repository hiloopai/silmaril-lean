module

public import Silmaril.Proofs.SSA.CASTimestampCollapse.Success

/-! Factor the singleton prefix before applying the shift or the ordinary view order. -/

public section
namespace SSA.CASTimestampCollapse.Proofs

open Nom RAV CASOutcomes CASViewRefinement
variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X] {l : A} {w : Val A}
  {r : Tree (thrSig A (Atomic.asig A)).R X} {d : Config A X}
  {m n : Mem A} {V : RA.View A} {h : Hist A} {B : Finset A}

theorem tree_init (fin : Tree.FinSupp A r) {i : Thr A}
    {t : Tree (thrSig A (Atomic.asig A)).R X} (ht : (St.init r).tree i = some t) :
    i = Thr.main ∧ t = r := by
  have hi := St.mem_threads.mpr ⟨_, ht⟩
  rw [St.threads_init, Finset.mem_singleton] at hi
  subst i
  exact ⟨rfl, Option.some.inj (ht.symm.trans (St.tree_init_main fin))⟩

private theorem tree_start (fin : Tree.FinSupp A r) {i : Thr A}
    {t : Tree (thrSig A (Atomic.asig A)).R X}
    (ht : (St.init (discard l w w r)).tree i = some t) :
    i = Thr.main ∧ t = discard l w w r :=
  tree_init (Tree.finSupp_node_const _ fin) ht

private theorem first (fin : Tree.FinSupp A r)
    (hs : RPoolStep (Atomic.mach A) (start (discard l w w r) V) m B d n) :
    ∃ reply U, Step l w w V m reply U n ∧ d = start r U := by
  unfold start at hs
  cases hs
  all_goals
    obtain ⟨rfl, eq⟩ := tree_start fin ‹(St.init (discard l w w r)).tree _ = _›
    have kinds := congrArg ActSig.Act.kind (Tree.node_act_inj eq)
    cases kinds
  obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj eq
  exact ⟨_, _, (CASDiscard.binder_empty ‹(Atomic.mach A).ActStep _ _ _ _ _›).2, rfl⟩

/-- The one-way rule at the addressed cell. Both successful and mismatching
branches are included, even if they coexist. -/
theorem discard_at (fin : Tree.FinSupp A r) (hc : Atomic.Chain m) (e : m.val l = some ⟨h⟩)
    (seen : h.firstTs ≤ V.ts l) (b : Bounded (Views.init V) m l h.lastTs)
    (safe : ¬ RPoolFaults (Atomic.mach A) (start r V) m) :
    ErasedLe (start (discard l w w r) V) m (start r V) m := by
  have next : ∀ x U n, Step l w w V m x U n → ErasedLe (start r U) n (start r V) m :=
    fun _ _ _ st => after_cas hc e b st safe
  refine ⟨?_, safe, ?_, ?_, ?_⟩
  · rintro ⟨_, _, hr, fault⟩
    cases hr with
    | refl =>
      unfold start at fault
      cases fault
      all_goals
        obtain ⟨rfl, eq⟩ := tree_start fin ‹(St.init (discard l w w r)).tree _ = _›
        have kinds := congrArg ActSig.Act.kind (Tree.node_act_inj eq)
        cases kinds
      obtain ⟨rfl, _⟩ := Tree.node_mk_inj eq
      have ok : (Atomic.mach A).step ⟨.inr .cas, ((l, w, w), V)⟩ m ≠ none := by
        rw [Atomic.step_cas, Atomic.acc_some e seen]
        exact Option.some_ne_none _
      exact ok (by assumption)
    | step hs hr =>
      obtain ⟨_, _, st, rfl⟩ := first fin hs
      exact (next _ _ _ st).safe ⟨_, _, hr, fault⟩
  · intro B x W p hx
    obtain ⟨_, _, _, st, hr⟩ := (discard_exits_iff fin).mp hx
    exact (next _ _ _ st).exits hr
  · rintro ⟨D, mem, more⟩
    rcases more _ _ mem with ⟨i, bot⟩ | ⟨_, _, _, hs, hd⟩
    · exact (Tree.bot_ne_node _ _ (tree_start fin bot).2).elim
    · obtain ⟨_, _, st, rfl⟩ := first fin hs
      exact (next _ _ _ st).diverges ⟨D, hd, more⟩
  · rintro ⟨_, _, hr, stuck⟩
    cases hr with
    | refl =>
      rcases stuck with ⟨_, disabled⟩ | ⟨_, _, _, _, _, blocked⟩
      · have hf : Tree.FinSupp A (discard l w w r) := Tree.finSupp_node_const _ fin
        exact (disabled Thr.main ⟨_, St.tree_init_main hf, St.enabledT_base _ _ _ _⟩).elim
      · exact (Atomic.not_blocked _ _ blocked).elim
    | step hs hr =>
      obtain ⟨_, _, st, rfl⟩ := first fin hs
      exact (next _ _ _ st).deadlocks ⟨_, _, hr, stuck⟩

end SSA.CASTimestampCollapse.Proofs
