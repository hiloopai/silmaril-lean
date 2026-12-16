module

public import Silmaril.Proofs.SSA.CASWinners.Flip.Step

public section
namespace SSA.CASWinners.Flip.Proofs

open Nom RAV
variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
    {out : Val A → X} {m n : Mem A} {V U : RA.View A} {B : Finset A}
    {c : St A (Atomic.asig A) X × Views A} {x : X} {k : ℕ}

theorem counted_iff :
    (∃ k, Counted c m B x U n k) ↔ RPoolExitsV (Atomic.mach A) c m B x U n := by
  constructor
  · rintro ⟨_, steps⟩
    induction steps with
    | done e => exact .done e
    | step hs _ ih => exact .step hs ih
  · intro steps
    induction steps with
    | done e => exact ⟨0, .done e⟩
    | step hs _ ih => obtain ⟨_, next⟩ := ih; exact ⟨_, .step hs next⟩

private theorem finish {l : A} {z : Option (Val A)} (run : Counted c m B x U n k)
    (stored : Stored l m z) (all : Tracks l out z c.1) :
    ∃ w, Candidate w ∧ x = out w ∧ ((z = none ∧ k = 1) ∨ (z = some w ∧ k = 0)) := by
  induction run generalizing z with
  | done hd =>
    have code := all _ _ (St.done_iff.1 hd).1
    generalize eq : Tree.ret _ = t at code
    cases code <;> try exact (Tree.ret_ne_node _ _ _ eq).elim
    exact ⟨_, stored.1, Tree.ret_inj eq, .inr ⟨rfl, rfl⟩⟩
  | step hs _ ih =>
    obtain ⟨z', here, track, he⟩ := advance stored all hs
    obtain ⟨w, win, ret, after⟩ := ih here track
    refine ⟨w, win, ret, ?_⟩
    rcases he with ⟨rfl, count⟩ | ⟨fresh, written, count⟩
    · rw [count, Nat.zero_add]; exact after
    · obtain ⟨_, noMore⟩ := after.resolve_left fun h => written h.1
      exact .inl ⟨fresh, by rw [count, noMore]⟩

-- At entry the main thread is the only thread and its only move is allocation.
private theorem initial_step (support : HasSupp (program out))
    (hs : RPoolStep (Atomic.mach A) (St.init (program out), Views.init V) m B c n) :
    ∃ l, writes m n = 0 ∧ Stored l n none ∧ Tracks l out none c.1 := by
  cases hs
  all_goals
    have here := ‹(St.init _).tree _ = _›
    have hi := St.mem_threads.2 ⟨_, here⟩
    rw [St.threads_init, Finset.mem_singleton] at hi
    cases hi
    have eq := Option.some.inj (here.symm.trans (St.tree_init_main support))
    have kinds := congrArg ActSig.Act.kind (Tree.node_act_inj eq)
    cases kinds
  rename_i arg κ b _ act
  obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj eq
  obtain ⟨_, step, mem, sub, _⟩ := act
  obtain ⟨_, _, _, _, t, ht, _, rfl⟩ := RAV.alloc_mem step mem sub
  refine ⟨b, writes_wr .., ⟨t, ht, _, FMap.val_insert_self ..⟩, ?_⟩
  change A at b
  change Tracks b out none (St.init (race out b))
  intro i u hu
  have hi := St.mem_threads.2 ⟨_, hu⟩
  rw [St.threads_init, Finset.mem_singleton] at hi
  subst i
  have sup : HasSupp (race out b) := hasSupp_sub support b
  rw [St.tree_init_main sup, Option.some.injEq] at hu
  exact hu ▸ Code.initial

theorem exactly_one (support : HasSupp (program out))
    (run : Counted (St.init (program out), Views.init V) m B x U n k) :
    k = 1 ∧ (x = out (.num 1) ∨ x = out (.num 2)) := by
  cases run with
  | done hd =>
    exact (Tree.ret_ne_node _ _ _
      (Option.some.inj ((St.done_iff.1 hd).1.symm.trans (St.tree_init_main support)))).elim
  | step hs next =>
    obtain ⟨l, zero, stored, track⟩ := initial_step support hs
    obtain ⟨w, win, result, count | ⟨bad, _⟩⟩ := finish next stored track
    · rw [zero, count.2]
      rcases win with rfl | rfl
      · exact ⟨rfl, .inl result⟩
      · exact ⟨rfl, .inr result⟩
    · cases bad

end SSA.CASWinners.Flip.Proofs
