module

public import Silmaril.Proofs.SSA.SSAClosurePaths.Simulation
public import Silmaril.SSA.SSAClosurePaths.Infinite.Thms
public import Silmaril.SSA.SSAClosurePaths.Finite.Thms

/-! The global register interpreter agrees with every rooted derivation at every finite prefix. -/

public section

namespace SSA.Closure.Paths.Proofs

open SSA.Ord Registers

variable {M : Schema} {I : Runtime M} {A B Z : Type} {p : Plan I A} {q : Plan I B}
    {R : A → B → Prop} {u : Process I Z} {v : Process I (Option Z)}

private def Matches (n : Nat) (u : Process I Z) (v : Process I (Option Z)) :=
  ∀ w, w.length < n → v w = success (u w)

private theorem Matches.tick {n} (h : Matches n u v) : Matches (n+1) u.tick v.tick := by
  rintro (_ | ⟨_ | _, w⟩) hw
  · rfl
  · exact h w (Nat.lt_of_succ_lt_succ hw)
  · rfl

private theorem Pairs.matches (he : Pairs R p q) {k : A → Process I Z} {l : B → Process I (Option Z)}
    {n} (hs : ∀ a b, R a b → Matches n (k a) (l b)) :
    Matches n (p.run k) (q.run l) := by
  induction he with
  | done h => exact hs _ _ h
  | ask _ ih =>
    rintro (_ | ⟨_ | ⟨y, r⟩, w⟩) hw
    · rfl
    · rfl
    · simp only [Plan.run, Process.ask]
      split
      · exact ih _ _ (Nat.lt_of_succ_lt hw)
      · rfl

variable (I) {Γ L : Ctx M.sig} {Q : Iface M.sig Γ L}
    {keep : Lab Q.N → Prop} {D : Q.KLab keep → Option (Q.KLab keep)}
    (G : Prog Q) (r : Flow.Rooted D) (d : Q.Der keep D Γ Q.inpName L Q.exitName none) (γ : I.ctx Γ)

include r in
private theorem linked_runs (n : Nat) {a : Graph.PC I Q keep D} {b} (h : Link a b) :
    Matches n ((Graph.machine I G).run a) ((machine I G).run b) := by
  induction n generalizing a b with
  | zero => exact fun _ he => (Nat.not_lt_zero _ he).elim
  | succ n ih =>
    refine (block_link I G r h).matches ?_
    rintro _ _ hh
    cases hh with
    | ret => rintro (_ | _) _ <;> rfl
    | jump e =>
      simp only [Sum.elim_inr, Machine.loop_eq]
      exact (ih e).tick

include r in
theorem register_run :
    (machine I G).run (start I Q γ) = success ∘ (Graph.machine I G).run (Graph.start I d γ) := by
  funext w
  exact linked_runs I G r (w.length + 1) (start_link I d γ) w (Nat.lt_succ_self _)

variable {I}

theorem success_inj {a b : Head I Z} : success a = success b ↔ a = b := by
  cases a <;> cases b <;> simp [success]

theorem success_along (t : Tape I) : Along (success ∘ u) t ↔ Along u t := by
  unfold Along
  apply forall_congr'
  intro n
  have e : nextHead (Z := Option Z) (t.get n) = success (nextHead (Z := Z) (t.get n)) := by
    cases t.get n <;> rfl
  rw [e, Function.comp_apply, success_inj]

theorem success_reaches {g : Machine I A Z} {f : Machine I B (Option Z)} {a b}
    (he : f.run b = success ∘ g.run a) (w : Word I) (z : Head I Z) :
    f.Reaches b w (success z) ↔ g.Reaches a w z := by
  rw [Machine.reaches_iff, Machine.reaches_iff, he, Function.comp_apply, success_inj]
  cases z <;> simp [success]

theorem no_fault {g : Machine I A (Option Z)} {a} (he : g.run a = success ∘ u) (w : Word I) :
    ¬ g.Reaches a w (.ret none) := by
  rw [Machine.reaches_iff, he]
  rintro ⟨_, hh⟩
  cases h : u w <;> simp [h, success] at hh

end SSA.Closure.Paths.Proofs
