module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.NativeFeedback.Defs
public import Silmaril.Semantics.Brookes.Divergence.Simulation.Thms

/-! A control projection that contracts bounded runs of silent dispatches. -/

public section

namespace Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.NativeFeedback

open Silmaril.Isotope.BrookesLetParIter.Divergence.NativeFeedback
open Silmaril.Semantics.Brookes.Divergence

universe u

variable {Store : Type u} {A X Y : Type}
variable {p : Machine Store X A} {q : Machine Store Y A}

/-- At a ready control, the full outgoing round maps to the projected round.
At a pending control, the sole transition is silent and decreases the rank. -/
structure Projection (p : Machine Store X A) (q : Machine Store Y A) where
  view : X → Y
  rank : X → Nat
  classify : ∀ x, (p.inspect x).map id (Round.map view) = q.inspect (view x) ∨
    ∃ next, p.inspect x = .inr (Round.pure next) ∧ view next = view x ∧ rank next < rank x

namespace Projection

theorem round_map_map {U V W : Type} (f : U → V) (g : V → W) (r : Round Store U) :
    (r.map f).map g = r.map (g ∘ f) := by
  unfold Round.map
  apply congrArg Round.mk
  funext label w
  apply propext
  constructor
  · rintro ⟨_, ⟨a, h, rfl⟩, e⟩
    exact ⟨a, h, e⟩
  · rintro ⟨a, h, e⟩
    exact ⟨f a, ⟨a, h, rfl⟩, e⟩

theorem round_map_pure {U V : Type} (f : U → V) (a : U) :
    (Round.pure (Store := Store) a).map f = Round.pure (f a) := by
  unfold Round.map Round.pure
  apply congrArg Round.mk
  funext label b
  apply propext
  constructor
  · rintro ⟨_, ⟨rfl, rfl⟩, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨a, ⟨rfl, rfl⟩, rfl⟩

private theorem ready_step {view : X → Y} {x next : X} {label}
    (ready : (p.inspect x).map id (Round.map view) = q.inspect (view x))
    (h : p.Steps x label next) : q.Steps (view x) label (view next) := by
  unfold Machine.Steps at *
  rw [← ready]
  cases inspect : p.inspect x with
  | inl _ => rw [inspect] at h; exact False.elim h
  | inr _ => rw [inspect] at h; exact ⟨next, h, rfl⟩

private theorem lift_step {view : X → Y} {x : X} {ynext label}
    (ready : (p.inspect x).map id (Round.map view) = q.inspect (view x))
    (h : q.Steps (view x) label ynext) :
    ∃ next, p.Steps x label next ∧ view next = ynext := by
  unfold Machine.Steps at *
  rw [← ready] at h
  cases inspect : p.inspect x <;> rw [inspect] at h
  · contradiction
  · exact h

private theorem ready_return {view : X → Y} {x : X} {a}
    (ready : (p.inspect x).map id (Round.map view) = q.inspect (view x))
    (h : p.inspect x = .inl a) : q.inspect (view x) = .inl a := by
  rw [← ready, h]
  rfl

private theorem lift_return {view : X → Y} {x : X} {a}
    (ready : (p.inspect x).map id (Round.map view) = q.inspect (view x))
    (h : q.inspect (view x) = .inl a) : p.inspect x = .inl a := by
  rw [← ready] at h
  cases inspect : p.inspect x with
  | inl b =>
    rw [inspect] at h
    change Sum.inl b = Sum.inl a at h
    exact congrArg Sum.inl (Sum.inl.inj h)
  | inr r =>
    rw [inspect] at h
    change Sum.inr (Round.map view r) = Sum.inl a at h
    cases h

/-- A pending chain reaches a ready control at the same store and projection. -/
private theorem normalize (proj : Projection p q) (x : X) (s : Store) :
    ∃ next log, p.Path (x, s) log (next, s) ∧ Machine.Path.visible log = [] ∧
      proj.view next = proj.view x ∧
      (p.inspect next).map id (Round.map proj.view) = q.inspect (proj.view next) := by
  rcases proj.classify x with ready | ⟨next, pending, view, less⟩
  · exact ⟨x, [], .nil _, rfl, rfl, ready⟩
  · obtain ⟨finish, log, path, visible, same, ready⟩ := normalize proj next s
    have step : p.Steps x .silent next := by
      unfold Machine.Steps
      rw [pending]
      exact ⟨rfl, rfl⟩
    exact ⟨finish, _, .cons step rfl path, visible, same.trans view, ready⟩
termination_by proj.rank x

def forward (proj : Projection p q) : Machine.WeakSimulation.{u, 0, 0, 0, 0} p q where
  Rank := Nat
  decrease := (· < ·)
  wellFounded := Nat.lt_wfRel.wf
  relates := fun rank x y => proj.rank x = rank ∧ proj.view x = y
  step := by
    rintro _ x _ next label s t ⟨rfl, rfl⟩ step realizes
    rcases proj.classify x with ready | ⟨target, pending, view, less⟩
    · exact ⟨_, _, [_], .cons (ready_step ready step) realizes (.nil _),
        List.append_nil _, ⟨rfl, rfl⟩, by simp⟩
    · unfold Machine.Steps at step
      rw [pending] at step
      obtain ⟨rfl, rfl⟩ := step
      change s = t at realizes
      subst t
      exact ⟨_, _, [], .nil _, rfl, ⟨rfl, view⟩, fun _ => less⟩
  returns := by
    rintro _ x _ a ⟨_, rfl⟩ returned s
    rcases proj.classify x with ready | ⟨next, pending, _, _⟩
    · exact ⟨_, [], .nil _, rfl, ready_return ready returned⟩
    · rw [returned] at pending
      cases pending

def backward (proj : Projection p q) : Machine.WeakSimulation.{u, 0, 0, 0, 0} q p where
  Rank := Nat
  decrease := (· < ·)
  wellFounded := Nat.lt_wfRel.wf
  relates := fun _ y x => proj.view x = y
  step := by
    rintro _ _ x ynext label s t rfl step realizes
    obtain ⟨ready, leading, path, visible, view, inspect⟩ := normalize proj x s
    rw [← view] at step
    obtain ⟨next, edge, nextView⟩ := lift_step inspect step
    refine ⟨0, next, leading ++ [(label, (next, t))], path.append (.cons edge realizes (.nil _)),
      ?_, nextView, by simp⟩
    rw [Machine.Path.visible_append, visible]
    exact List.append_nil _
  returns := by
    rintro _ _ x a rfl returned s
    obtain ⟨ready, log, path, visible, view, inspect⟩ := normalize proj x s
    rw [← view] at returned
    exact ⟨ready, log, path, visible, lift_return inspect returned⟩

theorem compare {left right : Pointed Store A} (l : Projection left.machine q)
    (r : Projection right.machine q) (entry : l.view left.entry = r.view right.entry) :
    left.MutuallySimulates right :=
  ⟨⟨l.forward.trans r.backward, ((0 : Nat), l.rank left.entry), _, ⟨rfl, rfl⟩, entry.symm⟩,
    ⟨r.forward.trans l.backward, ((0 : Nat), r.rank right.entry), _, ⟨rfl, rfl⟩, entry⟩⟩

end Projection

end Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.NativeFeedback
