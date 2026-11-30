module

public import Silmaril.Semantics.Brookes.Divergence.Simulation.Pure.Defs

public section

namespace Silmaril.Proofs.Semantics.Brookes.Divergence.Simulation.Pure

open Silmaril.Semantics.Brookes.Divergence

universe u v x

variable {Store : Type u} {A : Type v} {X : Type x}
variable {p : Machine Store X A} {entry : X} {result : A}

private theorem silent_return_path (rank : X → Nat)
    (decreases : ∀ ⦃x next⦄, p.Steps x .silent next → rank next < rank x)
    (progress : ∀ x, (∃ a, p.inspect x = .inl a) ∨ ∃ next, p.Steps x .silent next)
    (common : ∀ ⦃x a⦄, p.SilentReachable entry x → p.inspect x = .inl a → a = result)
    (s : Store) (x : X) (reached : p.SilentReachable entry x) :
    ∃ finish log, p.Path (x, s) log (finish, s) ∧ Machine.Path.visible log = [] ∧
      p.inspect finish = .inl result := by
  induction x using (measure rank).wf.induction with
  | h x ih =>
      rcases progress x with ⟨a, returned⟩ | ⟨next, step⟩
      · exact ⟨x, [], .nil _, rfl, common reached returned ▸ returned⟩
      · obtain ⟨finish, log, path, visible, returned⟩ :=
          ih next (decreases step) (reached.tail step)
        exact ⟨finish, (.silent, (next, s)) :: log, .cons step rfl path, visible, returned⟩

private def toReturning (rank : X → Nat)
    (silent_step : ∀ ⦃x label next⦄, p.Steps x label next →
      label = .silent ∧ rank next < rank x)
    (common : ∀ ⦃x a⦄, p.SilentReachable entry x → p.inspect x = .inl a → a = result) :
    Machine.WeakSimulation.{u,v,x,0,0} p (Machine.returning result) where
  Rank := Nat
  decrease := Nat.lt
  wellFounded := Nat.lt_wfRel.wf
  relates := fun fuel x _ => fuel = rank x ∧ p.SilentReachable entry x
  step := by
    rintro _ x _ next label s t ⟨rfl, reached⟩ hs hr
    obtain ⟨rfl, smaller⟩ := silent_step hs
    change s = t at hr
    subst t
    exact ⟨rank next, (), [], .nil _, rfl, ⟨rfl, reached.tail hs⟩, fun _ => smaller⟩
  returns := by
    intro _ _ _ a related returned s
    exact ⟨(), [], .nil _, rfl, congrArg Sum.inl (common related.2 returned).symm⟩

private def fromReturning (rank : X → Nat)
    (decreases : ∀ ⦃x next⦄, p.Steps x .silent next → rank next < rank x)
    (progress : ∀ x, (∃ a, p.inspect x = .inl a) ∨ ∃ next, p.Steps x .silent next)
    (common : ∀ ⦃x a⦄, p.SilentReachable entry x → p.inspect x = .inl a → a = result) :
    Machine.WeakSimulation.{u,v,0,x,0} (Machine.returning result) p where
  Rank := Unit
  decrease := emptyWf.rel
  wellFounded := emptyWf.wf
  relates := fun _ _ x => p.SilentReachable entry x
  step := by
    intro _ _ _ _ _ _ _ _ step _
    exact False.elim step
  returns := by
    intro _ _ x a reached returned s
    have same : result = a := Sum.inl.inj returned
    subst a
    exact silent_return_path rank decreases progress common s x reached

theorem pure_returning (p : Machine Store X A) (entry : X) (result : A) (rank : X → Nat)
    (silent_step : ∀ ⦃x label next⦄, p.Steps x label next →
      label = .silent ∧ rank next < rank x)
    (progress : ∀ x, (∃ a, p.inspect x = .inl a) ∨ ∃ next, p.Steps x .silent next)
    (common : ∀ ⦃x a⦄, p.SilentReachable entry x → p.inspect x = .inl a → a = result) :
    (∃ sim : Machine.WeakSimulation.{u,v,x,0,0} p (Machine.returning result),
      ∃ r, sim.relates r entry ()) ∧
    (∃ sim : Machine.WeakSimulation.{u,v,0,x,0} (Machine.returning result) p,
      ∃ r, sim.relates r () entry) :=
  ⟨⟨toReturning rank silent_step common, rank entry, rfl, .refl⟩,
    ⟨fromReturning rank (by
        intro x next step
        exact (silent_step step).2) progress common, (), .refl⟩⟩

end Silmaril.Proofs.Semantics.Brookes.Divergence.Simulation.Pure
