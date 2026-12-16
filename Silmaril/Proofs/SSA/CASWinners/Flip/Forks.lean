module

public import Silmaril.Proofs.SSA.CASWinners.Flip.Exits
public import Silmaril.Proofs.SSA.CASWinners.Flip.Total

public section
namespace SSA.CASWinners.Flip.Proofs

open Nom RAV
variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
    {out : Val A → X} {m : Mem A} {V : RA.View A} {l : A} {x : X}

private def Can (c : St A (Atomic.asig A) X × Views A) (m : Mem A) (x : X) : Prop :=
  ∀ ⦃k⦄, Budget c m k → ∃ B V n, RPoolExitsV (Atomic.mach A) c m B x V n

private theorem Can.prev {c d : St A (Atomic.asig A) X × Views A} {B : Finset A} {n : Mem A}
    (hs : RPoolStep (Atomic.mach A) c m B d n) (next : Can d n x) : Can c m x := by
  intro _ budget
  obtain ⟨_, rest, _⟩ := budget.step hs
  obtain ⟨_, _, _, run⟩ := next rest
  exact ⟨_, _, _, .step hs run⟩

-- Choose the first child to act. Progress supplies a completion, and
-- the history invariant forces its observation regardless of later choices.
private theorem choose_first {σ : St A (Atomic.asig A) X} {vs : Views A} {a : A} {d : Val A}
    (tree : σ.tree (.inl a) = some (child l d)) (hd : Candidate d)
    (all : Tracks l out none σ) (seen : 1 ≤ (vs.view (.inl a)).ts l)
    (e : m.val l = some ⟨Hist.one 1 Nat.zero_lt_one (.num 0, V)⟩) :
    Can (σ, vs) m (out d) := by
  let h := Hist.one 1 Nat.zero_lt_one (.num 0, V)
  let U := Atomic.casVw l (vs.view (.inl a)) h.last h.lastTs
  let n := m.insert l ⟨h.add (h.lastTs + 1) (Nat.succ_pos _) (d, U)⟩
  have win : CASOutcomes.Step l (.num 0) d (vs.view (.inl a)) m (.inr .unit) U n :=
    (CASOutcomes.success_iff e (Hist.chain_one 1 Nat.zero_lt_one _)).2
      ⟨by simpa using seen, Hist.lastVal_one .., rfl, rfl⟩
  apply Can.prev (.base tree win (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _))
  intro k budget
  obtain ⟨B, x, W, p, run⟩ := budget.exits
  obtain ⟨_, counted⟩ := counted_iff.2 run
  obtain ⟨w, stored, hit | miss⟩ := election (z := none) ⟨_, _, _, e⟩ hd win
  · have old : Tracks l out (some w) σ := fun i t ht => (all i t ht).elect rfl w
    have updated := old.set (St.mem_threads.2 ⟨_, tree⟩)
      (hasSupp_sub (St.hasSupp_tree tree) (.inr .unit)) Code.stop
    obtain ⟨_, _, rfl, bad | ⟨same, _⟩⟩ := finish counted stored updated
    · cases bad.1
    · cases Option.some.inj same
      rw [hit.2.1] at run
      exact ⟨B, W, p, run⟩
  · cases miss.1

private theorem forks (support : HasSupp (race out l)) (seen : 1 ≤ V.ts l)
    (e : m.val l = some ⟨Hist.one 1 Nat.zero_lt_one (.num 0, V)⟩)
    (result : x = out (.num 1) ∨ x = out (.num 2)) :
    Can (St.init (race out l), Views.init V) m x := by
  let σ := St.init (race out l)
  let vs := Views.init V
  obtain ⟨a, fresh⟩ := Infinite.exists_notMem_finset (supp (𝔸 := A) σ ∪ supp vs ∪ supp m)
  simp only [Finset.mem_union, not_or] at fresh
  have h₁ := St.tree_init_main support
  apply Can.prev (.fork h₁ fresh.1.1 fresh.1.2 fresh.2)
  let second : Program A X := Tree.node ⟨.inr .fork, PUnit.unit⟩
    (Sum.elim (collect out l a) (fun _ => child l (.num 2)))
  let σ₁ := (σ.setTree Thr.main second).addThr a (child l (.num 1))
  let vs₁ := vs.setView (.inl a) V
  have h₂ : σ₁.tree Thr.main = some second :=
    (St.tree_addThr_of_ne Sum.inr_ne_inl _).trans
      (St.tree_setTree_self σ.main_mem_threads (hasSupp_sub support (.inl a)))
  obtain ⟨b, fb⟩ := Infinite.exists_notMem_finset (insert a (supp (𝔸 := A) σ₁ ∪ supp vs₁ ∪ supp m))
  simp only [Finset.mem_insert, Finset.mem_union, not_or] at fb
  apply Can.prev (.fork h₂ fb.2.1.1 fb.2.1.2 fb.2.2)
  let σ₂ := (σ₁.setTree Thr.main (collect out l a b)).addThr b (child l (.num 2))
  let vs₂ := vs₁.setView (.inl b) V
  have ne : a ≠ b := Ne.symm fb.1
  have sep : (Sum.inl a : Thr A) ≠ .inl b := fun h => ne (Sum.inl.inj h)
  have main : σ₂.tree Thr.main = some (collect out l a b) :=
    (St.tree_addThr_of_ne Sum.inr_ne_inl _).trans
      (St.tree_setTree_self σ₁.main_mem_threads (hasSupp_sub (St.hasSupp_tree h₂) (.inl b)))
  have ca : σ₂.tree (.inl a) = some (child l (.num 1)) :=
    (St.tree_addThr_of_ne sep _).trans ((St.tree_setTree_of_ne Sum.inl_ne_inr _).trans
      (St.tree_addThr_self _ _ (hasSupp_sub support (.inr .unit))))
  have cb : σ₂.tree (.inl b) = some (child l (.num 2)) :=
    St.tree_addThr_self _ _ (hasSupp_sub (St.hasSupp_tree h₂) (.inr .unit))
  have dom : σ₂.thr.dom ⊆ {a, b} := by
    rw [show σ₂.thr.dom = insert b (insert a σ.thr.dom) by
      simp only [σ₂, σ₁, St.thr_dom_addThr, St.thr_dom_setTree]]
    change insert b (insert a (∅ : Finset A)) ⊆ {a, b}
    rw [Finset.insert_empty]
    rw [Finset.pair_comm]
  have va : 1 ≤ (vs₂.view (.inl a)).ts l := by
    unfold vs₂ vs₁
    rw [Views.view_setView_of_ne _ sep, Views.view_setView_self]; exact seen
  have vb : 1 ≤ (vs₂.view (.inl b)).ts l := by
    unfold vs₂; rw [Views.view_setView_self]; exact seen
  change Can (σ₂, vs₂) m x
  have all : Tracks l out none σ₂ := by
    rintro (i | _) t here
    · have mem := dom (St.inl_mem_threads.1 (St.mem_threads.2 ⟨_, here⟩))
      simp only [Finset.mem_insert, Finset.mem_singleton] at mem
      rcases mem with rfl | rfl
      · rw [Option.some.inj (here.symm.trans ca)]; exact .contender (.inl rfl)
      · rw [Option.some.inj (here.symm.trans cb)]; exact .contender (.inr rfl)
    · rw [Option.some.inj (here.symm.trans main)]
      exact .join fun _ => .join fun _ => .unshare (.free .ret)
  cases result with
  | inl r => rw [r]; exact choose_first ca (.inl rfl) all va e
  | inr r => rw [r]; exact choose_first cb (.inr rfl) all vb e

theorem possible (support : HasSupp (program out)) (result : x = out (.num 1) ∨ x = out (.num 2)) :
    ∃ B U n, RPoolExitsV (Atomic.mach A) (St.init (program out), Views.init V) m B x U n := by
  let σ := St.init (program out)
  let vs := Views.init V
  obtain ⟨l, fresh⟩ := Infinite.exists_notMem_finset (supp (𝔸 := A) σ ∪ supp vs ∪ supp m ∪ supp V)
  simp only [Finset.mem_union, not_or] at fresh
  let n := wr m l 1 Nat.zero_lt_one (.num 0) V
  have step : (Atomic.mach A).ActStep ⟨.inr .allocAt, (.num 0, V)⟩ m {l} (l, V.set l 1) n := by
    refine ⟨_, RAV.step_alloc _ V m, ⟨l, 1, Nat.zero_lt_one, fresh.1.2, ?_, fresh.2, rfl⟩,
      ?_, Finset.disjoint_singleton_left.mpr fresh.1.2⟩
    · rw [Val.supp_num]; simp
    · change {l} ⊆ supp (𝔸 := A) ((l, V.set l 1), n)
      rw [supp_prod, supp_prod, supp_name]
      exact Finset.subset_union_left.trans Finset.subset_union_left
  have hs := RPoolStep.base (𝒱 := vs) (St.tree_init_main support) step
    (Finset.disjoint_singleton_left.mpr fresh.1.1.1) (Finset.disjoint_singleton_left.mpr fresh.1.1.2)
  exact Can.prev hs (forks (V := V.set l 1) (hasSupp_sub support l) (by simp)
    (FMap.val_insert_self ..) result) (Budget.initial support)

end SSA.CASWinners.Flip.Proofs
