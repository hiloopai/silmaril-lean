module

public import Silmaril.SSA.SSAClosurePaths.Infinite.Defs
public import Silmaril.Proofs.SSA.SSAClosurePaths.Guard

/-! A productive stream crosses each finite plan after finitely many actions. -/

public section

namespace SSA.Closure.Paths.Proofs

open Process

variable {M : Schema} {I : Runtime M} {A Z : Type}
    {p : Process I Z} {t : Tape I} {q : Query I} {k : Reply I q → Process I Z}

theorem split_tick (h : Along p.tick t) :
    ∃ s, t = Stream'.cons none s ∧ Along p s := by
  have hd := h 0
  change Head.jump = nextHead t.head at hd
  cases e : t.head
  · refine ⟨t.tail, ?_, fun n => ?_⟩
    · rw [← e, Stream'.eta]
    · have hn := h (n+1)
      rw [Stream'.take_succ, e] at hn
      exact hn
  · rw [e] at hd; cases hd

private theorem split_ask (h : Along (ask q k) t) :
    ∃ y s, t = Stream'.cons (some ⟨q, y⟩) s ∧ Along (k y) s := by
  have hd := h 0
  change Head.ask q = nextHead t.head at hd
  cases e : t.head with
  | none => rw [e] at hd; cases hd
  | some a =>
    obtain ⟨q', y⟩ := a
    rw [e] at hd
    have eq : q = q' := Head.ask.inj hd
    subst q'
    refine ⟨y, t.tail, ?_, fun n => ?_⟩
    · rw [← e, Stream'.eta]
    · have hn := h (n+1)
      simp only [Stream'.take_succ, e, ask, dite_true] at hn
      exact hn

private theorem split_plan (b : Plan I A) (f : A → Process I Z) (h : Along (b.run f) t) :
    ∃ a w s, b.Exec w a ∧ t = Stream'.appendStream' w s ∧ Along (f a) s := by
  induction b generalizing t with
  | done a => exact ⟨a, [], t, .done a, rfl, h⟩
  | tick _ ih =>
    obtain ⟨s, rfl, hs⟩ := split_tick h
    obtain ⟨a, w, u, hb, rfl, hu⟩ := ih hs
    exact ⟨a, _, u, .tick hb, rfl, hu⟩
  | ask q k ih =>
    obtain ⟨y, s, rfl, hs⟩ := split_ask h
    obtain ⟨a, w, u, hb, rfl, hu⟩ := ih y hs
    exact ⟨a, _, u, .ask y hb, rfl, hu⟩

theorem split_step (g : Machine I A Z) (a : A) (h : Along (g.run a) t) :
    ∃ b w s, g.Step a w b ∧ t = Stream'.appendStream' w (Stream'.cons none s) ∧ Along (g.run b) s := by
  obtain ⟨z | b, w, s, e, rfl, hs⟩ := split_plan (g a) _ h
  · have hd := hs 0
    change Head.ret z = nextHead s.head at hd
    cases ht : s.head <;> rw [ht] at hd <;> cases hd
  · change Along (loop g.openRun b) s at hs
    rw [g.loop_eq] at hs
    obtain ⟨u, rfl, hu⟩ := split_tick hs
    exact ⟨b, w, u, e, rfl, hu⟩

private def Ready (n : Nat) (p : Process I Z) (s : Tape I) :=
  ∀ i, i < n → p (s.take i) = nextHead (s.get i)

private theorem ready_tick {n : Nat} (h : Ready n p t) :
    Ready (n+1) p.tick (Stream'.cons none t) := by
  rintro (_ | i) hi
  · rfl
  · exact h i (Nat.lt_of_succ_lt_succ hi)

private theorem ready_ask {n : Nat} (y : Reply I q) (h : Ready n (k y) t) :
    Ready (n+1) (ask q k) (Stream'.cons (some ⟨q, y⟩) t) := by
  rintro (_ | i) hi
  · rfl
  · simp only [Stream'.take_succ_cons, Stream'.get_succ_cons, ask, dite_true]
    exact h i (Nat.lt_of_succ_lt_succ hi)

private theorem ready_plan {b : Plan I A} {a : A} {w : Word I}
    (e : b.Exec w a) {f : A → Process I Z} {n : Nat} (h : Ready n (f a) t) :
    Ready n (b.run f) (Stream'.appendStream' w t) := by
  induction e with
  | done => exact h
  | tick _ ih => exact fun i hi => ready_tick (ih h) i (Nat.lt_succ_of_lt hi)
  | ask y _ ih => exact fun i hi => ready_ask y (ih h) i (Nat.lt_succ_of_lt hi)

theorem path_along (g : Machine I A Z) (a : A) (h : g.Path a t) : Along (g.run a) t := by
  obtain ⟨x, s, rfl, rfl, hs⟩ := h
  have ok (n : Nat) : ∀ i, Ready n (g.run (x i)) (s i) := by
    induction n with
    | zero => exact fun _ _ h => (Nat.not_lt_zero _ h).elim
    | succ n ih =>
      intro i
      obtain ⟨w, he, hw⟩ := hs i
      rw [hw]
      apply ready_plan he
      change Ready _ (loop g.openRun _) _
      rw [g.loop_eq]
      exact ready_tick (ih _)
  exact fun i => ok (i+1) 0 i (Nat.lt_succ_self _)

end SSA.Closure.Paths.Proofs
