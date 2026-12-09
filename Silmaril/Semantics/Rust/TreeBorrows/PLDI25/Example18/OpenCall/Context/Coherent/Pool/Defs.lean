module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool

open OpenCall (Program ResultRel)

/-- One slot's physical simulation, with effects of the chosen matches
available to the other slots. The finish effect includes the actual
source-only suffix and leaves the target state unchanged. -/
structure Component (target source : Program) (observe : ResultRel) where
  world : World
  sim : Simulation target source world observe
  effect : Sparse.State → Sparse.State → Sparse.State → Sparse.State → Prop
  advance : ∀ {r t s next}, sim.related r t s → Edge target t next →
    ∃ n r' back, Trace source n s back ∧ (n = 0 → r' < r) ∧ sim.related r' next back ∧
      effect t.2 s.2 next.2 back.2
  finish : ∀ {r t s v}, sim.related r t s → t.1.toResult = some v →
    ∃ n w back, Trace source n s (w.toExpr, back) ∧ world t.2 back ∧ observe v w ∧
      effect t.2 s.2 t.2 back

/-- Expose an existing coherent witness without promising a state effect.
A peer of this component must accept that effect in the compatibility
check. -/
@[expose] def Component.unrestricted {target source : Program} {world : World} {observe : ResultRel}
    (sim : Simulation target source world observe) : Component target source observe where
  world := world
  sim := sim
  effect := fun _ _ _ _ => True
  advance := by
    intro _ _ _ _ held actual
    obtain ⟨n, r, next, trace, smaller, later⟩ := sim.advance held actual
    exact ⟨n, r, next, trace, smaller, later, trivial⟩
  finish := by
    intro _ _ _ _ held result
    obtain ⟨w, n, next, trace, kept, values⟩ := sim.finish held result
    exact ⟨n, w, next, trace, kept, values, trivial⟩

/-- A selected component's permitted update preserves every unselected
component at its existing rank, including the world of a completed pair. -/
structure Compatible {target source : Program} {observe : ResultRel}
    (components : Nat → Component target source observe) : Prop where
  related : ∀ {i j r : Nat} {a b : Source.Expr} {t s t' s' : Sparse.State},
    i ≠ j → (components i).effect t s t' s' →
    (components j).sim.related r (a, t) (b, s) → (components j).sim.related r (a, t') (b, s')
  world : ∀ {i j : Nat} {t s t' s' : Sparse.State},
    i ≠ j → (components i).effect t s t' s' →
    (components j).world t s → (components j).world t' s'

/-- After a target result's source-only completion, keep the observed
values and their world available to other physical selections. -/
@[expose] def SlotRelated {target source : Program} {observe : ResultRel}
    (component : Component target source observe) (rank : Nat) (t s : Thread)
    (stateT stateS : Sparse.State) : Prop :=
  (∃ a b, t = asThread a ∧ s = asThread b ∧ component.sim.related rank (a, stateT) (b, stateS)) ∨
  (∃ v w, t = .inr v ∧ s = .inr w ∧ rank = 0 ∧ component.world stateT stateS ∧ observe v w)

@[expose] def Related {target source : Program} {observe : ResultRel}
    (components : Nat → Component target source observe) (rank : Nat → Nat)
    (t s : Example18.Pool) : Prop :=
  t.threads.length = s.threads.length ∧
  ∀ i a b, t.threads[i]? = some a → s.threads[i]? = some b →
    SlotRelated (components i) (rank i) a b t.state s.state

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool
