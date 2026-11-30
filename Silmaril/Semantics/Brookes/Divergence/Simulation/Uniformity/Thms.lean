module

public import Silmaril.Semantics.Brookes.Divergence.Simulation.Uniformity.Defs
public import Silmaril.Semantics.Brookes.Divergence.Simulation.Congruence.Thms
import Silmaril.Proofs.Semantics.Brookes.Divergence.Simulation.Uniformity.Returns
import Silmaril.Proofs.Semantics.Brookes.Divergence.Simulation.Uniformity.Bind
import Silmaril.Proofs.Semantics.Brookes.Divergence.Simulation.Uniformity.Feedback

public section

namespace Silmaril.Semantics.Brookes.Divergence

universe u v w o i x y z d r k

variable {Store : Type u} {A : Type v} {A' : Type w} {B : Type o}
  {X : Type x} {Y : Type y} {Z : Type z} {W : Type d}
  {p : Machine Store X A} {q : Machine Store Y A'}
  {m : Machine Store Z B} {n : Machine Store W B}
  {R : A → A' → Prop} {f : A → A'}

theorem Machine.mapReturn_steps {a b : X} {label : Label Store} :
    (p.mapReturn f).Steps a label b ↔ p.Steps a label b :=
  Proofs.Semantics.Brookes.Divergence.Simulation.Uniformity.mapReturn_steps

theorem Machine.mapReturn_returns {x : X} {b : A'} :
    (p.mapReturn f).inspect x = .inl b ↔ ∃ a, p.inspect x = .inl a ∧ f a = b :=
  Proofs.Semantics.Brookes.Divergence.Simulation.Uniformity.mapReturn_returns

/-- A forward simulation of the mapped machine matches the graph of the result map. -/
@[expose] def Machine.WeakSimulation.relMapForward (sim : (p.mapReturn f).WeakSimulation.{u,w,x,y,r} q) :
    p.RelSimulation.{u,v,w,x,y,r} q (fun a b => f a = b) where
  Rank := sim.Rank
  decrease := sim.decrease
  wellFounded := sim.wellFounded
  relates := sim.relates
  step := by
    intro _ _ _ _ _ _ _ h hs hr
    exact sim.step h (Machine.mapReturn_steps.mpr hs) hr
  returns := by
    intro _ _ _ _ h ret s
    obtain ⟨y', log, path, word, terminal⟩ :=
      sim.returns h (Machine.mapReturn_returns.mpr ⟨_, ret, rfl⟩) s
    exact ⟨_, y', log, path, word, terminal, rfl⟩

/-- A reverse simulation of a mapped machine recovers an actual target
payload whose image is the source payload. -/
@[expose] def Machine.WeakSimulation.relMapBackward (sim : q.WeakSimulation.{u,w,y,x,r} (p.mapReturn f)) :
    q.RelSimulation.{u,w,v,y,x,r} p (fun b a => f a = b) where
  Rank := sim.Rank
  decrease := sim.decrease
  wellFounded := sim.wellFounded
  relates := sim.relates
  step := by
    intro _ _ _ _ _ _ _ h hs hr
    obtain ⟨r', x', log, path, word, related, dec⟩ := sim.step h hs hr
    exact ⟨r', x', log, (Proofs.Semantics.Brookes.Divergence.Simulation.Uniformity.mappedPath path), word, related, dec⟩
  returns := by
    intro _ _ _ _ h ret s
    obtain ⟨x', log, path, word, terminal⟩ := sim.returns h ret s
    obtain ⟨a, actual, matchReturn⟩ := Machine.mapReturn_returns.mp terminal
    exact ⟨a, x', log, (Proofs.Semantics.Brookes.Divergence.Simulation.Uniformity.mappedPath path), word, actual, matchReturn⟩

/-- Weaken the return relation without changing steps, controls or ranks. -/
@[expose] def Machine.RelSimulation.mono {S : A → A' → Prop}
    (sim : p.RelSimulation.{u,v,w,x,y,r} q R) (h : ∀ a b, R a b → S a b) :
    p.RelSimulation.{u,v,w,x,y,r} q S where
  Rank := sim.Rank
  decrease := sim.decrease
  wellFounded := sim.wellFounded
  relates := sim.relates
  step := sim.step
  returns := by
    intro _ _ _ _ rel ret s
    obtain ⟨b, y', log, path, word, terminal, returned⟩ := sim.returns rel ret s
    exact ⟨b, y', log, path, word, terminal, h _ b returned⟩

/-- Bind machines whose first phases return related values and whose
continuations compare at each related pair of return values. -/
@[expose] def Machine.RelSimulation.bind
    (first : p.RelSimulation.{u,v,w,x,y,r} q R) (next : m.WeakSimulation.{u,o,z,d,k} n)
    (enterP : A → Z) (enterQ : A' → W)
    (entries : ∀ a b, R a b → ∃ rank, next.relates rank (enterP a) (enterQ b)) :
    Machine.WeakSimulation.{u,o,max x z,max y d,max r k} (p.bind m enterP) (q.bind n enterQ) where
  Rank := first.Rank ⊕ next.Rank
  decrease := Sum.Lex first.decrease next.decrease
  wellFounded := Sum.lex_wf first.wellFounded next.wellFounded
  relates := Machine.WeakSimulation.BindRel first.relates next.relates
  step := by
    intro _ _ _ _ _ _ _ h hs hr
    exact Proofs.Semantics.Brookes.Divergence.Simulation.Uniformity.bind_step first next entries h hs hr
  returns := by
    intro _ _ _ _ h ret s
    exact Proofs.Semantics.Brookes.Divergence.Simulation.Uniformity.bind_returns first next h ret s

section Feedback

variable {I : Type i} {L : A → Type x} {M : A' → Type y}
  {l : I → A} {m : I → A'}
  {p : (a : A) → Machine Store (L a) (B ⊕ A)}
  {q : (b : A') → Machine Store (M b) (B ⊕ A')}

/-- Lift the square between body families at related indices through feedback.
A matched continue has the target's silent return path and an actual
dispatch, which can reset the rank for the next invocation. -/
@[expose] def Machine.RelSimulation.feedback
    (square : ∀ i, Machine.RelSimulation.{u,max o v,max o w,x,y,r}
      (p (l i)) (q (m i)) (Machine.LoopReturnRel (Machine.FeedbackRel l m)))
    (enterP : ∀ a, L a) (enterQ : ∀ b, M b)
    (entries : ∀ i, ∃ rank, (square i).relates rank (enterP (l i)) (enterQ (m i))) :
    Machine.WeakSimulation.{u,o,max v x,max w y,max i r}
      (Machine.feedback p enterP) (Machine.feedback q enterQ) where
  Rank := PSigma fun i => (square i).Rank
  decrease := PSigma.Lex emptyWf.rel fun i => (square i).decrease
  wellFounded := (PSigma.lex emptyWf fun i => ⟨_, (square i).wellFounded⟩).wf
  relates := Machine.FeedbackControlRel fun i => (square i).relates
  step := by
    intro _ _ _ _ _ _ _ h hs hr
    exact Proofs.Semantics.Brookes.Divergence.Simulation.Uniformity.feedback_step square entries h hs hr
  returns := by
    intro _ _ _ _ h ret s
    exact Proofs.Semantics.Brookes.Divergence.Simulation.Uniformity.feedback_returns square h ret s

/-- Both the seed and each continue result enter the target body at a related
state. Every visible edge matches literally throughout the seeded iteration. -/
@[expose] def Machine.RelSimulation.iterateMachines
    {SeedX : Type z} {SeedY : Type d} {seedP : Machine Store SeedX A} {seedQ : Machine Store SeedY A'}
    (seed : seedP.RelSimulation.{u,v,w,z,d,k} seedQ (Machine.FeedbackRel l m))
    (square : ∀ i, Machine.RelSimulation.{u,max o v,max o w,x,y,r}
      (p (l i)) (q (m i)) (Machine.LoopReturnRel (Machine.FeedbackRel l m)))
    (enterP : ∀ a, L a) (enterQ : ∀ b, M b)
    (entries : ∀ i, ∃ rank, (square i).relates rank (enterP (l i)) (enterQ (m i))) :
    Machine.WeakSimulation.{u,o,max z v x,max d w y,max k i r}
      (seedP.iterateMachines p enterP) (seedQ.iterateMachines q enterQ) :=
  seed.bind (Machine.RelSimulation.feedback square enterP enterQ entries)
    (fun a => ⟨a, enterP a⟩) (fun b => ⟨b, enterQ b⟩) (by
      rintro _ _ ⟨i, rfl, rfl⟩
      obtain ⟨rank, h⟩ := entries i
      exact ⟨⟨i, rank⟩, .body h⟩)

end Feedback

end Silmaril.Semantics.Brookes.Divergence
