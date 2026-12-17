module

public import Silmaril.Proofs.SSA.CASViewRefinement.Runs
public import Silmaril.SSA.CASDiscard.Thms

/-! Ignoring the reply of one CAS on Neel Krishnaswami's physical RA scheduler. -/

public section
namespace SSA.CASViewRefinement.Proofs

open Nom RAV CASOutcomes
variable {A : Type} {h : Hist A} {l : A} {w y : Val A}

/-- On a chain the last value alone decides whether a match can write. -/
theorem chain_iff (hc : h.Chain) (floor : ℕ) : MismatchOnly h floor w ↔ h.lastVal ≠ w := by
  constructor
  · intro hmis
    apply hmis _ _ (h.reads_last floor)
    by_contra used
    exact Nat.not_succ_le_self _ (Hist.le_lastTs used)
  · intro ne t e hr free
    rw [(hc.reads_eq_last hr free).2]
    exact ne

variable [DecidableEq A] [Infinite A] {m n p : Mem A} {V U W : RA.View A} {B : Finset A}
  {reply : Val A ⊕ PUnit.{1}}

theorem take_success (e : m.val l = some ⟨h⟩) (seen : h.firstTs ≤ V.ts l)
    {t : ℕ} {f : Val A × RA.View A} (hr : h.Reads (V.ts l) t f)
    (free : h.msg (t + 1) = none) (matchVal : f.1 = w) :
    Step l w y V m (.inr .unit) (Atomic.casVw l V f t)
      (m.insert l ⟨h.add (t + 1) (Nat.succ_pos t) (y, Atomic.casVw l V f t)⟩) := by
  refine ⟨_, (Atomic.step_cas ..).trans (Atomic.acc_some e seen), ?_,
    Finset.empty_subset _, Finset.disjoint_empty_left _⟩
  exact ⟨_, _, ⟨t, f, hr, .inr ⟨matchVal, free, rfl⟩⟩, rfl⟩

/-- Exact on arbitrary histories once the first timestamp is visible. -/
theorem mismatchOnly_iff (e : m.val l = some ⟨h⟩) (seen : h.firstTs ≤ V.ts l) :
    MismatchOnly h (V.ts l) w ↔ ¬ ∃ U n, CASOutcomes.Step l w y V m (.inr .unit) U n := by
  constructor
  · rintro only ⟨U, n, _, hs, mem, sub, _⟩
    obtain ⟨_, _, t, f, hr, a | b⟩ := Atomic.cas_mem e hs mem sub
    · cases a.2.1
    · exact only t f hr b.2.1 b.1
  · intro no t f hr free eq
    exact no ⟨_, _, take_success e seen hr free eq⟩

theorem cas_safe (e : m.val l = some ⟨h⟩) (seen : h.firstTs ≤ V.ts l) :
    (Atomic.mach A).step ⟨.inr .cas, ((l, w, y), V)⟩ m ≠ none := by
  rw [Atomic.step_cas, Atomic.acc_some e seen]
  exact Option.some_ne_none _

variable {X : Type} [Nominal A X] {r : Tree (thrSig A (Atomic.asig A)).R X}
  {d : Config A X} {x : X}

theorem finite_discard (fin : Tree.FinSupp A r) : Tree.FinSupp A (discard l w y r) :=
  Tree.finSupp_node_const _ fin

theorem at_main (fin : Tree.FinSupp A r) :
    (St.init (discard l w y r)).tree Thr.main = some (discard l w y r) :=
  St.tree_init_main (finite_discard fin)

private theorem tree_start (fin : Tree.FinSupp A r) {i : Thr A}
    {t : Tree (thrSig A (Atomic.asig A)).R X}
    (ht : (St.init (discard l w y r)).tree i = some t) :
    i = Thr.main ∧ t = discard l w y r := by
  have hi := St.mem_threads.mpr ⟨_, ht⟩
  rw [St.threads_init, Finset.mem_singleton] at hi
  subst i
  exact ⟨rfl, Option.some.inj (ht.symm.trans (St.tree_init_main (finite_discard fin)))⟩

private theorem first (fin : Tree.FinSupp A r)
    (hs : RPoolStep (Atomic.mach A) (start (discard l w y r) V) m B d n) :
    B = ∅ ∧ ∃ reply U, Step l w y V m reply U n ∧ d = start r U := by
  unfold start at hs
  cases hs
  all_goals
    obtain ⟨rfl, eq⟩ := tree_start fin ‹(St.init (discard l w y r)).tree _ = _›
    have kinds := congrArg ActSig.Act.kind (Tree.node_act_inj eq)
    cases kinds
  obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj eq
  obtain ⟨empty, st⟩ := CASDiscard.binder_empty ‹(Atomic.mach A).ActStep _ _ _ _ _›
  exact ⟨empty, _, _, st, rfl⟩

theorem prefix_safe (fin : Tree.FinSupp A r) (e : m.val l = some ⟨h⟩)
    (seen : h.firstTs ≤ V.ts l)
    (next : ∀ b U n, Step l w y V m b U n → ¬ RPoolFaults (Atomic.mach A) (start r U) n) :
    ¬ RPoolFaults (Atomic.mach A) (start (discard l w y r) V) m := by
  rintro ⟨_, _, reach, fault⟩
  cases reach with
  | refl =>
    unfold start at fault
    cases fault
    all_goals
      obtain ⟨rfl, eq⟩ := tree_start fin ‹(St.init (discard l w y r)).tree _ = _›
      have kinds := congrArg ActSig.Act.kind (Tree.node_act_inj eq)
      cases kinds
    obtain ⟨rfl, _⟩ := Tree.node_mk_inj eq
    exact cas_safe e seen (by assumption)
  | step hs hr =>
    obtain ⟨_, _, _, st, rfl⟩ := first fin hs
    exact next _ _ _ st ⟨_, _, hr, fault⟩

/-- Factor an actual returning schedule at the ignored CAS, including successful writes. -/
theorem discard_exits_iff (fin : Tree.FinSupp A r) :
    RPoolExitsV (Atomic.mach A) (start (discard l w y r) V) m B x W p ↔
      ∃ b U n, CASOutcomes.Step l w y V m b U n ∧
        RPoolExitsV (Atomic.mach A) (start r U) n B x W p := by
  constructor
  · intro hx
    cases hx with
    | done hd =>
      exact (Tree.ret_ne_node _ _ _ (Option.some.inj
        ((St.done_iff.mp hd).1.symm.trans (at_main fin)))).elim
    | step hs hr =>
      obtain ⟨rfl, _, _, st, rfl⟩ := first fin hs
      rw [Finset.empty_union]
      exact ⟨_, _, _, st, hr⟩
  · rintro ⟨b, U, n, st, hr⟩
    have hs : RPoolStep (Atomic.mach A) (start (discard l w y r) V) m ∅ (start r U) n :=
      .base (at_main fin) st (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
    simpa only [Finset.empty_union] using RPoolExitsV.step hs hr

/-- A single mismatching CAS can only restrict a safe continuation. The desired
value is arbitrary. The continuation may use any physical action or thread node. -/
theorem discard_refines (fin : Tree.FinSupp A r) (e : m.val l = some ⟨h⟩)
    (seen : h.firstTs ≤ V.ts l) (only : MismatchOnly h (V.ts l) w)
    (safe : ¬ RPoolFaults (Atomic.mach A) (start r V) m) :
    Refines (start (discard l w y r) V) m (start r V) m := by
  have next : ∀ b U n, Step l w y V m b U n → Refines (start r U) n (start r V) m := by
    rintro (b | ⟨⟩) U n hs
    · obtain ⟨_, _, rfl, _, P, _, rfl⟩ := (mismatch_iff e).mp hs
      exact refines ⟨rfl, ⟨RA.View.le_sup_left _ _, fun _ => .none, fun _ => .none⟩,
        MLe.refl _⟩ safe
    · exact ((mismatchOnly_iff e seen).mp only ⟨_, _, hs⟩).elim
  refine ⟨prefix_safe fin e seen (fun b U n st => (next b U n st).safe), safe, ?_, ?_, ?_⟩
  · intro B x W p hx
    obtain ⟨_, _, _, st, hr⟩ := (discard_exits_iff fin).mp hx
    exact (next _ _ _ st).exits hr
  · rintro ⟨D, mem, more⟩
    rcases more _ _ mem with ⟨i, bot⟩ | ⟨_, _, _, hs, hd⟩
    · exact (Tree.bot_ne_node _ _ (tree_start fin bot).2).elim
    · obtain ⟨_, _, _, st, rfl⟩ := first fin hs
      exact (next _ _ _ st).diverges ⟨D, hd, more⟩
  · rintro ⟨_, _, hr, stuck⟩
    cases hr with
    | refl =>
      rcases stuck with ⟨_, disabled⟩ | ⟨_, _, _, _, _, blocked⟩
      · exact (disabled Thr.main ⟨_, at_main fin, St.enabledT_base _ _ _ _⟩).elim
      · exact (Atomic.not_blocked _ _ blocked).elim
    | step hs hr =>
      obtain ⟨_, _, _, st, rfl⟩ := first fin hs
      exact (next _ _ _ st).deadlocks ⟨_, _, hr, stuck⟩

end SSA.CASViewRefinement.Proofs
