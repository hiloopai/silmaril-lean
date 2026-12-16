module

public import Silmaril.SSA.SSAClosurePaths.Defs

/-! Finite-prefix uniqueness of recursive block equations. -/

public section

namespace SSA.Closure.Paths

variable {M : Schema} {I : Runtime M} {A B Z : Type}

namespace Process

variable {f g : (A → Process I Z) → A → Process I Z}
  {p q : Process I Z} {n : Nat}

theorem Agree.tick (h : Agree n p q) : Agree (n + 1) p.tick q.tick := by
  rintro (_ | ⟨_ | _, w⟩) hw
  · rfl
  · exact h w (Nat.lt_of_succ_lt_succ hw)
  · rfl

theorem Agree.weaken (h : Agree (n + 1) p q) : Agree n p q :=
  fun w hw => h w (Nat.lt_succ_of_lt hw)

theorem Near.ask {x : Query I} {k l : Reply I x → Process I Z} (h : Near n k l) :
    Agree n (ask x k) (ask x l) := by
  rintro (_ | ⟨_ | ⟨y, r⟩, w⟩) hw
  · rfl
  · rfl
  · simp only [Process.ask]
    split
    · exact h _ _ (Nat.lt_of_succ_lt hw)
    · rfl

theorem near_ext {k l : A → Process I Z} (h : ∀ n, Near n k l) : k = l := by
  funext a w
  exact h _ a w (Nat.lt_succ_self _)

theorem loop_near (h : ∀ k l, Near n k l → Near n (f k) (g l)) :
    Near n (loop f) (loop g) := by
  have eq (i) : Near n (unfold f i) (unfold g i) := by
    induction i with
    | zero => exact fun _ _ _ => rfl
    | succ i ih => exact fun a => (h _ _ ih a).tick.weaken
  exact fun a w hw => eq _ a w hw

private theorem stabilize (h : Causal f) (n : Nat) :
    ∀ i j, n ≤ i → n ≤ j → Near n (unfold f i) (unfold f j) := by
  induction n with
  | zero => exact fun _ _ _ _ _ _ hw => (Nat.not_lt_zero _ hw).elim
  | succ n ih =>
    rintro (_ | i) (_ | j) hi hj <;> try omega
    exact fun a => (h n _ _ (ih i j (by omega) (by omega)) a).tick

theorem loop_eq (h : Causal f) (a : A) : loop f a = tick (f (loop f) a) := by
  funext w
  have eq : Near w.length (unfold f w.length) (loop f) := by
    intro x v hv
    exact stabilize h (v.length + 1) _ _ hv (le_refl _) x v (Nat.lt_succ_self _)
  exact (h _ _ _ eq a).tick w (Nat.lt_succ_self _)

theorem loop_unique (h : Causal f) (k : A → Process I Z)
    (eq : ∀ a, k a = tick (f k a)) : k = loop f := by
  apply near_ext
  intro n
  induction n with
  | zero => exact fun _ _ hw => (Nat.not_lt_zero _ hw).elim
  | succ n ih =>
    intro a
    rw [eq, loop_eq h]
    exact (h n _ _ ih a).tick

end Process

open Process

theorem Plan.run_bind (p : Plan I A) (f : A → Plan I B) (k : B → Process I Z) :
    (p.bind f).run k = p.run (fun a => (f a).run k) := by
  induction p with
  | done => rfl
  | tick p ih => exact congrArg Process.tick ih
  | ask q _ ih => exact congrArg (Process.ask q) (funext ih)

theorem Plan.run_near {n : Nat} {k l : A → Process I Z} (h : Near n k l) (p : Plan I A) :
    Agree n (p.run k) (p.run l) := by
  induction p with
  | done a => exact h a
  | tick _ ih => exact ih.tick.weaken
  | ask _ _ ih => exact Near.ask ih

theorem Machine.causal (g : Machine I A Z) : Causal g.openRun := by
  intro n k l h a
  apply Plan.run_near
  rintro (z | b)
  · exact fun _ _ => rfl
  · exact h b

theorem Machine.loop_eq (g : Machine I A Z) (a : A) : loop g.openRun a = tick (g.run a) :=
  Process.loop_eq g.causal a

end SSA.Closure.Paths
