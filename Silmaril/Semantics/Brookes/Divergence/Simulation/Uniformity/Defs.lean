module

public import Silmaril.Semantics.Brookes.Divergence.Simulation.Congruence.Defs

/-! # Ranked comparison with related return values -/

@[expose] public section

namespace Silmaril.Semantics.Brookes.Divergence

universe u v w x y r

variable {Store : Type u} {A : Type v} {B : Type w} {X : Type x} {Y : Type y}

/-- Change returned values while retaining every control and step. -/
def Machine.mapReturn (p : Machine Store X A) (f : A → B) : Machine Store X B where
  inspect x := (p.inspect x).map f id

/-- A ranked weak simulation between machines that may have different return
types. A matched return must exhibit an actual target payload related to
the source payload. -/
structure Machine.RelSimulation (p : Machine Store X A) (q : Machine Store Y B)
    (R : A → B → Prop) where
  Rank : Type r
  decrease : Rank → Rank → Prop
  wellFounded : WellFounded decrease
  relates : Rank → X → Y → Prop
  step : ∀ ⦃rank x y next label s t⦄, relates rank x y →
    p.Steps x label next → label.Realizes s t →
    ∃ rank' y' log, q.Path (y, s) log (y', t) ∧ Machine.Path.visible log = label.trace ∧
      relates rank' next y' ∧ (log = [] → decrease rank' rank)
  returns : ∀ ⦃rank x y a⦄, relates rank x y → p.inspect x = .inl a → ∀ s,
    ∃ b y' log, q.Path (y, s) log (y', s) ∧ Machine.Path.visible log = [] ∧
      q.inspect y' = .inl b ∧ R a b

/-- Bidirectional ranked weak simulations at two entries. -/
structure Machine.Bilateral (p : Machine Store X A) (x : X) (q : Machine Store Y A) (y : Y) where
  forward : p.WeakSimulation.{u,v,x,y,r} q
  backward : q.WeakSimulation.{u,v,y,x,r} p
  forwardEntry : ∃ rank, forward.relates rank x y
  backwardEntry : ∃ rank, backward.relates rank y x

/-- Match iteration states by a common index. Its two images need not be
injective. -/
def Machine.FeedbackRel {I : Type r} (left : I → A) (right : I → B) (a : A) (b : B) : Prop :=
  ∃ i, left i = a ∧ right i = b

/-- Exits agree and continue results must carry related states. -/
inductive Machine.LoopReturnRel {C : Type r} (R : A → B → Prop) :
    (C ⊕ A) → (C ⊕ B) → Prop where
  | exit (c : C) : LoopReturnRel R (.inl c) (.inl c)
  | again {a b} (h : R a b) : LoopReturnRel R (.inr a) (.inr b)

/-- The controls of both body invocations carry the images of the same
index. The body's rank is kept in that index's fiber. -/
inductive Machine.FeedbackControlRel {I : Type r} {L : A → Type x} {M : B → Type y}
    {ρ : I → Type u} {l : I → A} {m : I → B}
    (rel : (i : I) → ρ i → L (l i) → M (m i) → Prop) :
    PSigma ρ → Sigma L → Sigma M → Prop where
  | body {i rank x y} (h : rel i rank x y) :
      FeedbackControlRel rel ⟨i, rank⟩ ⟨l i, x⟩ ⟨m i, y⟩

end Silmaril.Semantics.Brookes.Divergence
