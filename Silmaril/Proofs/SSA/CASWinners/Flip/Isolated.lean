module

public import Silmaril.Proofs.SSA.CASWinners.Flip.Progress
import Silmaril.Proofs.SSA.CASWinners.Flip.Budget

public section
namespace SSA.CASWinners.Flip.Proofs

open Nom RAV
variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {c d : St A (Atomic.asig A) X × Views A} {m n : Mem A} {k : ℕ}

private def Tidy (c : St A (Atomic.asig A) X × Views A) : Prop :=
  c.1.lk = FMap.empty ∧ c.2.lk = FMap.empty ∧ c.2.thr.dom = c.1.thr.dom

omit [Infinite A] in
private theorem domain {σ : St A (Atomic.asig A) X} {v : Views A} (h : Tidy (σ, v))
    {i : Thr A} (hi : i ∈ σ.threads) (V : RA.View A) : (v.setView i V).thr.dom = σ.thr.dom := by
  cases i with
  | inr _ => exact h.2.2
  | inl a =>
    change insert a v.thr.dom = σ.thr.dom
    rw [h.2.2, Finset.insert_eq_of_mem (St.inl_mem_threads.mp hi)]

omit [Infinite A] [DecidableEq A] [Nominal A X] in
private theorem kinds {a : (thrSig A (Atomic.asig A)).Act} {κ : _ → Program A X}
    (h : Head (Tree.node a κ)) :
    (∃ k, a.kind = .inl k) ∨ a.kind = .inr .fork ∨ a.kind = .inr .join ∨ a.kind = .inr .stop := by
  generalize eq : Tree.node a κ = t at h
  cases h <;> rw [Tree.node_act_inj eq]
  · exact .inl ⟨_, rfl⟩
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr rfl))

private theorem Tidy.step (h : Tidy c) (heads : ∀ i t, c.1.tree i = some t → Head t)
    {B : Finset A} (hs : RPoolStep (Atomic.mach A) c m B d n) : Tidy d := by
  obtain ⟨σ, v⟩ := c
  cases hs
  all_goals
    have tr := ‹σ.tree _ = _›
    have hi := St.mem_threads.mpr ⟨_, tr⟩
  case base =>
    refine ⟨(St.lk_setTree ..).trans h.1, ?_, (domain h hi _).trans (St.thr_dom_setTree ..).symm⟩
    cases ‹Thr A› <;> exact h.2.1
  case fork =>
    refine ⟨(St.lk_addThr ..).trans ((St.lk_setTree ..).trans h.1), h.2.1, ?_⟩
    rw [St.thr_dom_addThr, St.thr_dom_setTree]
    exact congrArg (insert _) h.2.2
  case join =>
    refine ⟨(St.lk_dropThr ..).trans ((St.lk_setTree ..).trans h.1), ?_, ?_⟩
    · cases ‹Thr A› <;> exact h.2.1
    · rw [St.thr_dom_dropThr, St.thr_dom_setTree]
      exact congrArg (fun D : Finset A => D.erase _) (domain h hi _)
  all_goals
    rcases kinds (heads _ _ tr) with ⟨_, bad⟩ | bad | bad | bad <;> cases bad

omit [Infinite A] in
private theorem shape (h : Budget c m k) :
    (∃ x, c.1.tree Thr.main = some (Tree.ret x) ∧ c.1.thr.dom = ∅ ∧ k = 0) ∨
      ∀ i t, c.1.tree i = some t → Head t := by
  obtain ⟨main, plan, kids, _⟩ := h
  rename_i σ vs o D B uCost u _
  have all : Head u → ∀ i t, σ.tree i = some t → Head t := by
    intro head i t tr
    rcases kids.actor main tr with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ | rfl
    · exact head
    · exact .act
    · exact .stop
  cases plan with
  | ret => exact .inl ⟨_, main, kids.dom, by simp [Finset.subset_empty.mp kids.sub]⟩
  | alloc | unshare | free => exact .inr (all .act)
  | fork => exact .inr (all .fork)
  | join => exact .inr (all .join)

omit [Infinite A] [DecidableEq A] in
private theorem empty {Y : Type} {f : FMap A Y} (h : f.dom = ∅) : f = FMap.empty :=
  FMap.ext_val (funext fun _ => FMap.val_eq_none (by rw [h]; simp))

private theorem build (b : Budget c m k) (h : Tidy c) : Isolated c m := by
  induction k using Nat.strong_induction_on generalizing c m with
  | ind k ih =>
    obtain ⟨σ, v⟩ := c
    rcases shape b with ⟨x, ret, dom, _⟩ | heads
    · have s : σ = St.init (Tree.ret x) := Prod.ext
        (Subtype.ext (Option.some.inj (ret.trans (St.tree_init_main (Tree.finSupp_ret x)).symm)))
        (Prod.ext (empty dom) h.1)
      have w : v = Views.init v.main := Prod.ext rfl (Prod.ext (empty (h.2.2.trans dom)) h.2.1)
      rw [s, w]
      exact .ret
    · rcases b.progress with ⟨_, x, done⟩ | ⟨en, _⟩
      · have head := heads Thr.main _ (congrArg some done.1)
        generalize e : Tree.ret x = t at head
        cases head <;> exact (Tree.ret_ne_node _ _ _ e).elim
      · refine .more heads en b.not_fault fun _ _ _ hs => ?_
        obtain ⟨j, next, eq⟩ := b.step hs
        exact ih j (by omega) next (h.step heads hs)

theorem isolated {out : Val A → X} (hs : HasSupp (program out)) (V : RA.View A) (m : Mem A) :
    Isolated (St.init (program out), Views.init V) m :=
  build (Budget.initial hs) ⟨rfl, rfl, rfl⟩

end SSA.CASWinners.Flip.Proofs
