module

public import Silmaril.SSA.Refinement.RunUniformity.Escape.Defs
import Silmaril.Proofs.SSA.Refinement.RunUniformity.Budget
import Mathlib.Data.Nat.Find

/-!
# Following shortest paths to the next observer move

Independent results for **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §4.15 (O), revision
`e4bd9661e941d1788c6ad5e4a84aba8863290c72`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Sys.MarkBudget.Proofs

variable {Z : Type*} {U : Sys Z} {s t : Z} {n k : ℕ}

theorem delay_sim {R : Z → Z → Prop} (sim : U.Sim U R) (rel : R s t)
    (h : Delay U n k s) : Delay U n k t := by
  induction h generalizing t with
  | now m c =>
    obtain ⟨_, _, mv, _, r⟩ := sim.move _ _ _ _ rel m
    exact .now mv (can_transfer sim r c)
  | wait a _ ih =>
    obtain ⟨_, step, r⟩ := sim.step _ _ _ rel a
    exact .wait step (ih r)

private theorem available (h : Can U k s) (lt : n < k) : ∃ j, Delay U n j s := by
  induction h with
  | zero => omega
  | more m c _ => exact ⟨0, .now m (can_le c (by omega))⟩
  | pre a c ih =>
    rcases a with step | ⟨_, move⟩
    · obtain ⟨j, p⟩ := ih lt
      exact ⟨j + 1, .wait step p⟩
    · exact ⟨0, .now move (can_le c lt.le)⟩

private theorem can_of_delay (h : Delay U n k s) : Can U n s := by
  induction h with
  | now m c => exact .pre (.inr ⟨_, m⟩) c
  | wait a _ ih => exact .pre (.inl a) ih

variable {path : ℕ → Z}

theorem escape_many (h : Escape U s path) (i : ℕ) : Many U (path i) := by
  intro m
  obtain ⟨_, ge, _, d, _⟩ := h.optimal i m
  exact can_le (can_of_delay d) ge

theorem no_shortcut (h : Escape U s path) {i j : ℕ} (lt : i < j) (m : ℕ) :
    ∃ n ≥ m, ∃ k, Delay U n k (path j) ∧ ¬ Delay U n k (path i) := by
  obtain ⟨n, ge, k, d, low⟩ := h.optimal j m
  refine ⟨n, ge, k, d, fun early => ?_⟩
  have pre : ∀ i k, Delay U n k (path i) → Delay U n (i + k) (path 0) := by
    intro u
    induction u with
    | zero => simp only [Nat.zero_add, imp_self, implies_true]
    | succ u ih =>
      intro v a
      rw [Nat.succ_add, ← Nat.add_succ]
      exact ih _ (.wait (h.step u) a)
  have := low _ (pre i k early)
  omega

/-- Minimize the quiet rank *inside* a trap. Now every possible
next observer move, even an unmarked one, loses unbounded demand. -/
private theorem before_move (h : Many U s) (no : ¬ U.Inf s) (rank : Z → ℕ)
    (step : ∀ v w, U.step v w → rank w ≤ rank v)
    (quiet : ∀ v w, U.move v false w → rank w < rank v) :
    ∃ t, U.Reach s t ∧ Many U t ∧
      ∀ v b w, U.SReach t v → U.move v b w → ¬ Many U w := by
  classical
  obtain ⟨t, r, ht, lose⟩ := trap h no
  have existsRank : ∃ k, ∃ v, U.Reach t v ∧ Many U v ∧ rank v = k :=
    ⟨_, t, .refl _, ht, rfl⟩
  obtain ⟨a, ha, many, eq⟩ := Nat.find_spec existsRank
  refine ⟨a, r.trans ha, many, fun v b w p m hw => ?_⟩
  have q := ha.trans p.reach
  cases b
  · have min := Nat.find_min' existsRank ⟨w, q.trans (.move m), hw, rfl⟩
    have le : ∀ {u}, U.SReach a u → rank u ≤ rank a := by
      intro u e
      induction e with
      | refl => exact le_rfl
      | tail _ a ih => exact (step _ _ a).trans ih
    exact (not_lt_of_ge min (((quiet v w m).trans_le (le p)).trans_eq eq))
  · exact lose v w q m hw

/-- At a fixed pre-move state only bounded demands can be
discharged immediately. No uniform bound on waiting is used. -/
private theorem bounded_now (reps : ∀ b, FiniteReps U (U.move t b))
    (loss : ∀ b w, U.move t b w → ¬ Many U w) :
    ∃ m, ∀ n ≥ m, ¬ Delay U n 0 t := by
  have each : ∀ b, ∃ m, ∀ n ≥ m, ¬ ∃ v, U.move t b v ∧ Can U n v := by
    intro b
    by_contra! fail
    obtain ⟨v, mv, large⟩ := select (P := fun v n => Can U n v)
      (reps b) (fun sim r c => can_transfer sim r c) fail
    apply loss b v mv
    intro j
    obtain ⟨_, hj, c⟩ := large j
    exact can_le c hj
  choose m small using each
  refine ⟨max (m false) (m true), fun n hn a => ?_⟩
  cases a with
  | @now _ _ b mv c =>
    exact small b n (by cases b <;> omega) ⟨_, mv, c⟩

private def Optimal (U : Sys Z) (a : Z) (i : ℕ) (x : Z) (n : ℕ) : Prop :=
  ∃ k, Delay U n k x ∧ ∀ j, Delay U n j a → i + k ≤ j

theorem escape_of_failure (h : Many U s) (no : ¬ U.Inf s)
    (reps : ∀ t, U.Reach s t → FiniteReps U (U.step t) ∧ ∀ b, FiniteReps U (U.move t b))
    (rank : Z → ℕ) (step : ∀ v w, U.step v w → rank w ≤ rank v)
    (quiet : ∀ v w, U.move v false w → rank w < rank v) :
    ∃ path, Escape U s path := by
  classical
  obtain ⟨a, r, many, loss⟩ := before_move h no rank step quiet
  let P := fun i x => U.SReach a x ∧ Often (Optimal U a i x)
  have start : P 0 a := by
    refine ⟨.refl, fun n => ?_⟩
    have k := available (many (n + 1)) (Nat.lt_succ_self n)
    exact ⟨n, le_rfl, Nat.find k, Nat.find_spec k,
      fun _ d => by simpa only [Nat.zero_add] using Nat.find_min' k d⟩
  have advance : ∀ i (x : {v // P i v}), ∃ y : {v // P (i + 1) v}, U.step x.val y.val := by
    rintro i ⟨x, pre, best⟩
    obtain ⟨st, mv⟩ := reps x (r.trans pre.reach)
    obtain ⟨m, stop⟩ := bounded_now mv (fun b w => loss x b w pre)
    have go : Often (fun n => ∃ y, U.step x y ∧ Optimal U a (i + 1) y n) := by
      intro j
      obtain ⟨n, ge, _ | k, d, low⟩ := best (max m j)
      · exact (stop n ((le_max_left _ _).trans ge) d).elim
      cases d with
      | wait e d =>
        exact ⟨n, (le_max_right _ _).trans ge, _, e, k, d, fun l p => by have := low l p; omega⟩
    obtain ⟨y, e, good⟩ := select st (by
      rintro R u v n sim rel ⟨k, d, low⟩
      exact ⟨k, delay_sim sim rel d, low⟩) go
    exact ⟨⟨y, pre.tail e, good⟩, e⟩
  choose next legal using advance
  let xs : (i : ℕ) → {v // P i v} := Nat.rec ⟨a, start⟩ next
  exact ⟨fun i => (xs i).val, r, fun i => legal i (xs i), fun i => (xs i).property.2, loss⟩

end SSA.Sys.MarkBudget.Proofs
