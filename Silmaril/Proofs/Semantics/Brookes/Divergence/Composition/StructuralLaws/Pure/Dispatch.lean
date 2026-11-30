module

public import Silmaril.Semantics.Brookes.Divergence.Composition.Defs
public import Silmaril.Semantics.Brookes.Divergence.Simulation.Defs

public section

namespace Silmaril.Proofs.Semantics.Brookes.Divergence.Composition.StructuralLaws.Pure

open Silmaril.Semantics.Brookes.Divergence

universe u v w x y z

variable {Store : Type u} {A : Type v} {B : Type w} {Y : A → Type y}

private abbrev withDispatch (a : A) (branch : (a : A) → Machine Store (Y a) B)
    (entry : (a : A) → Y a) :=
  (Machine.returning a).bind (Machine.indexed branch) (fun a => ⟨a, entry a⟩)

private inductive Related (a : A) (entry : (a : A) → Y a) :
    Nat → (Unit ⊕ Sigma Y) → Y a → Prop where
  | waiting : Related a entry 1 (.inl ()) (entry a)
  | dispatched (x : Y a) : Related a entry 0 (.inr ⟨a, x⟩) x

private theorem dispatch {a : A} {branch : (a : A) → Machine Store (Y a) B}
    {entry : (a : A) → Y a} :
    (withDispatch a branch entry).Steps (.inl ()) .silent (.inr ⟨a, entry a⟩) :=
  ⟨rfl, rfl⟩

private theorem steps_after {a : A} {branch : (a : A) → Machine Store (Y a) B}
    {entry : (a : A) → Y a} {x : Y a} {label : Label Store} {dest : Unit ⊕ Sigma Y} :
    (withDispatch a branch entry).Steps (.inr ⟨a, x⟩) label dest ↔
      ∃ y, (branch a).Steps x label y ∧ dest = .inr ⟨a, y⟩ := by
  cases h : (branch a).inspect x with
  | inl b => simp [withDispatch, Machine.Steps, Machine.bind, Machine.indexed, h]
  | inr round =>
    simp only [withDispatch, Machine.Steps, Machine.bind, Machine.indexed, h, Sum.map_inr, Round.map]
    constructor
    · rintro ⟨_, ⟨y, hs, rfl⟩, rfl⟩
      exact ⟨y, hs, rfl⟩
    · rintro ⟨y, hs, rfl⟩
      exact ⟨_, ⟨y, hs, rfl⟩, rfl⟩

private theorem returns_after {a : A} {branch : (a : A) → Machine Store (Y a) B}
    {entry : (a : A) → Y a} {x : Y a} {b : B} :
    (withDispatch a branch entry).inspect (.inr ⟨a, x⟩) = .inl b ↔
      (branch a).inspect x = .inl b := by
  cases h : (branch a).inspect x <;> simp [withDispatch, Machine.bind, Machine.indexed, h]

private def forward (a : A) (branch : (a : A) → Machine Store (Y a) B) (entry : (a : A) → Y a) :
    (withDispatch a branch entry).WeakSimulation (branch a) where
  Rank := Nat
  decrease := (· < ·)
  wellFounded := Nat.lt_wfRel.wf
  relates := Related a entry
  step := by
    intro k x y dest label s t hr hs hstore
    cases hr with
    | waiting =>
      have h : label = .silent ∧ dest = .inr ⟨a, entry a⟩ := hs
      rcases h with ⟨rfl, rfl⟩
      have eq : s = t := hstore
      subst t
      exact ⟨0, _, [], .nil _, rfl, .dispatched _, fun _ => Nat.zero_lt_one⟩
    | dispatched =>
      obtain ⟨y, h, rfl⟩ := steps_after.mp hs
      exact ⟨0, y, _, .cons h hstore (.nil _), by simp [Machine.Path.visible], .dispatched y, by simp⟩
  returns := by
    intro k x y b hr h s
    cases hr with
    | waiting => cases h
    | dispatched => exact ⟨_, [], .nil _, rfl, returns_after.mp h⟩

private def reverse (a : A) (branch : (a : A) → Machine Store (Y a) B) (entry : (a : A) → Y a) :
    (branch a).WeakSimulation (withDispatch a branch entry) where
  Rank := Nat
  decrease := (· < ·)
  wellFounded := Nat.lt_wfRel.wf
  relates k y x := Related a entry k x y
  step := by
    intro k y x dest label s t hr hs hstore
    have lift (x : Y a) (h : (branch a).Steps x label dest) :
        (withDispatch a branch entry).Steps (.inr ⟨a, x⟩) label (.inr ⟨a, dest⟩) :=
      steps_after.mpr ⟨dest, h, rfl⟩
    cases hr with
    | waiting =>
      exact ⟨0, _, _, .cons dispatch rfl (.cons (lift _ hs) hstore (.nil _)),
        by simp [Machine.Path.visible, Label.trace], .dispatched _, by simp⟩
    | dispatched =>
      exact ⟨0, _, _, .cons (lift _ hs) hstore (.nil _),
        by simp [Machine.Path.visible], .dispatched _, by simp⟩
  returns := by
    intro k y x b hr h s
    cases hr with
    | waiting =>
      exact ⟨_, _, .cons dispatch rfl (.nil _), rfl, returns_after.mpr h⟩
    | dispatched => exact ⟨_, [], .nil _, rfl, returns_after.mpr h⟩

theorem compare_returning_bind (a : A) (branch : (a : A) → Machine Store (Y a) B)
    (entry : (a : A) → Y a) :
    let p := (Machine.returning a).bind (Machine.indexed branch) (fun a => ⟨a, entry a⟩)
    (∃ sim : Machine.WeakSimulation.{u, w, _, _, 0} p (branch a),
      ∃ k, sim.relates k (.inl ()) (entry a)) ∧
    (∃ sim : Machine.WeakSimulation.{u, w, _, _, 0} (branch a) p,
      ∃ k, sim.relates k (entry a) (.inl ())) :=
  ⟨⟨forward a branch entry, (1 : Nat), Related.waiting⟩, ⟨reverse a branch entry, (1 : Nat), Related.waiting⟩⟩

private def returnedSimulation {X : Type x} {V : Type z} {p : Machine Store X B}
    {q : Machine Store V B} {x : X} {y : V} {b : B}
    (hp : p.inspect x = .inl b) (hq : q.inspect y = .inl b) : p.WeakSimulation q where
  Rank := Unit
  decrease := emptyWf.rel
  wellFounded := emptyWf.wf
  relates _ a c := a = x ∧ c = y
  step := by
    rintro _ _ _ _ _ _ _ ⟨rfl, rfl⟩ hs _
    simp [Machine.Steps, hp] at hs
  returns := by
    rintro _ _ _ c ⟨rfl, rfl⟩ h s
    have eq := Sum.inl.inj (hp.symm.trans h)
    exact ⟨_, [], .nil _, rfl, eq ▸ hq⟩

theorem compare_return_controls {X : Type x} {V : Type z} {p : Machine Store X B}
    {q : Machine Store V B} {x : X} {y : V} {b : B}
    (hp : p.inspect x = .inl b) (hq : q.inspect y = .inl b) :
    (∃ sim : Machine.WeakSimulation.{u, w, x, z, 0} p q, ∃ k, sim.relates k x y) ∧
    (∃ sim : Machine.WeakSimulation.{u, w, z, x, 0} q p, ∃ k, sim.relates k y x) :=
  ⟨⟨returnedSimulation hp hq, (), rfl, rfl⟩, ⟨returnedSimulation hq hp, (), rfl, rfl⟩⟩

end Silmaril.Proofs.Semantics.Brookes.Divergence.Composition.StructuralLaws.Pure
