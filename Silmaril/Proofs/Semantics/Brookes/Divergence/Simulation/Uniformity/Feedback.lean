module

public import Silmaril.Semantics.Brookes.Divergence.Simulation.Uniformity.Defs
import Silmaril.Semantics.Brookes.Divergence.Composition.Thms
import Silmaril.Semantics.Brookes.Divergence.Simulation.Thms

public section

namespace Silmaril.Proofs.Semantics.Brookes.Divergence.Simulation.Uniformity

open Silmaril.Semantics.Brookes.Divergence

universe u v w o i x y r

variable {Store : Type u} {A : Type v} {A' : Type w} {B : Type o} {I : Type i}
  {X : A → Type x} {Y : A' → Type y}
  {l : I → A} {m : I → A'}
  {p : (a : A) → Machine Store (X a) (B ⊕ A)}
  {q : (b : A') → Machine Store (Y b) (B ⊕ A')}
  {enterP : ∀ a, X a} {enterQ : ∀ b, Y b}
  (square : ∀ i, Machine.RelSimulation.{u,max o v,max o w,x,y,r}
    (p (l i)) (q (m i)) (Machine.LoopReturnRel (Machine.FeedbackRel l m)))

theorem feedback_step
    (entries : ∀ i, ∃ rank, (square i).relates rank (enterP (l i)) (enterQ (m i)))
    {rank x y next label s t}
    (related : Machine.FeedbackControlRel (fun i => (square i).relates) rank x y)
    (hs : (Machine.feedback p enterP).Steps x label next) (hr : label.Realizes s t) :
    ∃ rank' y' log, (Machine.feedback q enterQ).Path (y, s) log (y', t) ∧
      Machine.Path.visible log = label.trace ∧
      Machine.FeedbackControlRel (fun i => (square i).relates) rank' next y' ∧
      (log = [] → PSigma.Lex emptyWf.rel (fun i => (square i).decrease) rank' rank) := by
  cases related with
  | @body i rank x y h =>
    cases hi : (p (l i)).inspect x with
    | inr round =>
      obtain ⟨x', stepRound, rfl⟩ : ∃ x', round.step label x' ∧ Sigma.mk (l i) x' = next := by
        simpa [Machine.feedback, Machine.Steps, hi, Round.map] using hs
      have step : (p (l i)).Steps x label x' := by simpa [Machine.Steps, hi] using stepRound
      obtain ⟨rank', y', log, path, word, rel, dec⟩ := (square i).step h step hr
      have lifted := path.map (q := Machine.feedback q enterQ) (Sigma.mk (m i))
        (fun {_ _ _} hs => Machine.feedback_steps_body hs)
      exact ⟨⟨i, rank'⟩, ⟨m i, y'⟩, _, lifted, (Machine.Path.visible_map _ log).trans word,
        .body rel, fun empty => .right i (dec (List.map_eq_nil_iff.mp empty))⟩
    | inl result =>
      cases result with
      | inl b => simp [Machine.feedback, Machine.Steps, hi] at hs
      | inr a =>
        have dispatch : label = .silent ∧ next = Sigma.mk a (enterP a) := by
          simpa [Machine.feedback, Machine.Steps, hi, Round.pure] using hs
        rcases dispatch with ⟨rfl, rfl⟩
        change s = t at hr
        subst t
        obtain ⟨result, y', log, path, word, returned, returnsRel⟩ := (square i).returns h hi s
        cases returnsRel with
        | @again _ b related =>
          obtain ⟨i', ha, hb⟩ := related
          subst a
          subst b
          obtain ⟨rank', rel⟩ := entries i'
          have lifted := path.map (q := Machine.feedback q enterQ) (Sigma.mk (m i))
            (fun {_ _ _} hs => Machine.feedback_steps_body hs)
          have step : (Machine.feedback q enterQ).Steps ⟨m i, y'⟩ .silent ⟨m i', enterQ (m i')⟩ := by
            simp [Machine.feedback, Machine.Steps, returned, Round.pure]
          have finish : (Machine.feedback q enterQ).Path (⟨m i, y'⟩, s)
              [(.silent, (⟨m i', enterQ (m i')⟩, s))] (⟨m i', enterQ (m i')⟩, s) :=
            .cons step rfl (.nil _)
          refine ⟨⟨i', rank'⟩, _, _, lifted.append finish, ?_, .body rel, by simp⟩
          rw [Machine.Path.visible_append, Machine.Path.visible_map, word]
          rfl

theorem feedback_returns {rank x y b}
    (related : Machine.FeedbackControlRel (fun i => (square i).relates) rank x y)
    (returned : (Machine.feedback p enterP).inspect x = .inl b) (s : Store) :
    ∃ y' log, (Machine.feedback q enterQ).Path (y, s) log (y', s) ∧
      Machine.Path.visible log = [] ∧ (Machine.feedback q enterQ).inspect y' = .inl b := by
  cases related with
  | @body i rank x y h =>
    have hi : (p (l i)).inspect x = .inl (.inl b) := by
      cases eq : (p (l i)).inspect x with
      | inr round => simp [Machine.feedback, eq] at returned
      | inl result =>
        cases result <;> simp [Machine.feedback, eq] at returned ⊢
        exact returned
    obtain ⟨result, y', log, path, word, terminal, resultRel⟩ := (square i).returns h hi s
    cases resultRel with
    | exit =>
      have lifted := path.map (q := Machine.feedback q enterQ) (Sigma.mk (m i))
        (fun {_ _ _} hs => Machine.feedback_steps_body hs)
      refine ⟨⟨m i, y'⟩, _, lifted, (Machine.Path.visible_map _ log).trans word, ?_⟩
      simp [Machine.feedback, terminal]

end Silmaril.Proofs.Semantics.Brookes.Divergence.Simulation.Uniformity
