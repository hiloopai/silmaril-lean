module

public import Silmaril.Proofs.SSA.CASWinners.Flip.Budget
import Silmaril.SSA.CASWinners.Interval.Thms

public section
namespace SSA.CASWinners.Flip.Proofs

open Nom RAV
variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
    {g m n : Mem A} {c : St A (Atomic.asig A) X × Views A}
    {out : Val A → X} {V U : RA.View A} {x : X} {B : Finset A} {k : ℕ}

private theorem Framed.subset (h : Framed g c m k) : supp (𝔸 := A) g ⊆ supp m := by
  obtain ⟨_, _, _, _, rfl⟩ := h
  unfold remainder
  split
  · exact Finset.Subset.refl _
  · exact FMap.supp_erase_subset ..

private theorem Framed.returned (h : Framed g c m k) (run : RPoolExitsV (Atomic.mach A) c m B x U n) :
    n = g ∧ Disjoint B (supp (𝔸 := A) g) ∧ c.2.view Thr.main ≤ U := by
  induction run generalizing k with
  | done hd =>
    obtain ⟨main, plan, _, _, keep⟩ := h
    have eq := Option.some.inj ((St.done_iff.1 hd).1.symm.trans main)
    cases plan <;> try exact (Tree.ret_ne_node _ _ _ eq).elim
    exact ⟨keep, Finset.disjoint_empty_left _, le_rfl⟩
  | step s _ ih =>
    obtain ⟨_, next, _⟩ := h.step s
    obtain ⟨frame, fresh, view⟩ := ih next
    exact ⟨frame, Finset.disjoint_union_left.2 ⟨s.disjoint_mem.mono_right h.subset, fresh⟩,
      (pool_view_le s (St.main_mem_threads _) (St.main_mem_threads _)).trans view⟩

theorem clean (support : HasSupp (program out))
    (run : RPoolExitsV (Atomic.mach A) (St.init (program out), Views.init V) m B x U n) :
    n = m ∧ Disjoint B (supp (𝔸 := A) m) ∧ V ≤ U ∧ ∃ l ∈ B, V.ts l = 0 ∧ 0 < U.ts l := by
  have h : Framed m (St.init (program out), Views.init V) m 9 :=
    .mk (St.tree_init_main support) (Plan.program out) (Roster.empty rfl) (by simp [Visible]) rfl
  obtain ⟨frame, fresh, growth⟩ := h.returned run
  refine ⟨frame, fresh, growth, ?_⟩
  cases run with
  | done hd =>
    exact (Tree.ret_ne_node _ _ _
      (Option.some.inj ((St.done_iff.1 hd).1.symm.trans (St.tree_init_main support)))).elim
  | step hs tail =>
    obtain ⟨_, next, _⟩ := h.step hs
    have view := (next.returned tail).2.2
    cases hs
    all_goals
      have here := ‹(St.init _).tree _ = _›
      have hi := St.mem_threads.2 ⟨_, here⟩
      rw [St.threads_init, Finset.mem_singleton] at hi
      cases hi
      have eq := Option.some.inj (here.symm.trans (St.tree_init_main support))
      have kinds := congrArg ActSig.Act.kind (Tree.node_act_inj eq)
      cases kinds
    rename_i arg κ l _ act
    obtain ⟨rfl, _⟩ := Tree.node_mk_inj eq
    obtain ⟨_, step, mem, sub, _⟩ := act
    obtain ⟨rfl, _, _, new, t, ht, rfl, _⟩ := RAV.alloc_mem step mem sub
    change A at l
    refine ⟨l, Finset.mem_union_left _ (Finset.mem_singleton_self _), RA.View.ts_eq_zero new, ?_⟩
    exact ht.trans_le (by simpa [Views.view_setView_self] using view l)

end SSA.CASWinners.Flip.Proofs
