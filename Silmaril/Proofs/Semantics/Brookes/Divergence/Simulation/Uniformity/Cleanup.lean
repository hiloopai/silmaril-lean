module

public import Silmaril.Semantics.Brookes.Divergence.Simulation.Uniformity.Bilateral
import Silmaril.Semantics.Brookes.Divergence.Composition.Thms

public section

namespace Silmaril.Proofs.Semantics.Brookes.Divergence.Simulation.Uniformity

open Silmaril.Semantics.Brookes.Divergence

universe u v w x

variable {Store : Type u} {A : Type v} {B : Type w} {X : Type x}
  (p : Machine Store X A) (f : A → B)

abbrev returnBind := p.bind (Machine.indexed fun a => Machine.returning (f a))
  (fun a => ⟨a, ()⟩)

-- The index of an indexed return is represented by a dependent pair.
abbrev targetEntry (a : A) : Sigma (fun _ : A => Unit) := ⟨a, ()⟩

inductive ReturnRel : Nat → X → (X ⊕ Sigma (fun _ : A => Unit)) → Prop where
  | running (x : X) : ReturnRel 1 x (.inl x)
  | finished (x : X) (a : A) (h : p.inspect x = .inl a) : ReturnRel 0 x (.inr (targetEntry a))

private theorem return_at (a : A) :
    (returnBind p f).inspect (.inr (targetEntry a)) = .inl (f a) := rfl

private theorem dispatch {x : X} {a : A} (ret : p.inspect x = .inl a) :
    (returnBind p f).Steps (.inl x) .silent (.inr (targetEntry a)) := by
  simp [returnBind, Machine.bind, Machine.Steps, ret, Round.pure]

theorem cleanupForwardStep {rank x y x' label s t} (related : ReturnRel p rank x y)
    (hs : (p.mapReturn f).Steps x label x') (hr : label.Realizes s t) :
    ∃ rank' y' log, (returnBind p f).Path (y, s) log (y', t) ∧
      Machine.Path.visible log = label.trace ∧ ReturnRel p rank' x' y' ∧
      (log = [] → rank' < rank) := by
  have step := Machine.mapReturn_steps.mp hs
  cases related with
  | running x =>
    exact ⟨1, .inl x', [(_, (.inl x', t))],
      .cons (Machine.bind_steps_left_iff.mpr step) hr (.nil _),
      by simp [Machine.Path.visible], .running _, by simp⟩
  | finished x a ret => simp [Machine.Steps, ret] at step

theorem cleanupForwardReturns {rank x y b} (related : ReturnRel p rank x y)
    (ret : (p.mapReturn f).inspect x = .inl b) (s : Store) :
    ∃ y' log, (returnBind p f).Path (y, s) log (y', s) ∧
      Machine.Path.visible log = [] ∧ (returnBind p f).inspect y' = .inl b := by
  obtain ⟨a, source, same⟩ := Machine.mapReturn_returns.mp ret
  cases related with
  | running x =>
    exact ⟨.inr (targetEntry a), [(.silent, (.inr (targetEntry a), s))],
      .cons (dispatch p f source) rfl (.nil _), rfl,
      (return_at p f a).trans (congrArg Sum.inl same)⟩
  | finished x a' known =>
    have eq : a' = a := Sum.inl.inj (known.symm.trans source)
    subst a'
    exact ⟨_, [], .nil _, rfl, (return_at p f a).trans (congrArg Sum.inl same)⟩

theorem cleanupBackwardStep {rank x y y' label s t} (related : ReturnRel p rank x y)
    (hs : (returnBind p f).Steps y label y') (hr : label.Realizes s t) :
    ∃ rank' x' log, (p.mapReturn f).Path (x, s) log (x', t) ∧
      Machine.Path.visible log = label.trace ∧ ReturnRel p rank' x' y' ∧
      (log = [] → rank' < rank) := by
  cases related with
  | running x =>
    cases y' with
    | inl x' =>
      exact ⟨1, x', [(_, (x', t))],
        .cons (Machine.mapReturn_steps.mpr (Machine.bind_steps_left_iff.mp hs)) hr (.nil _),
        by simp [Machine.Path.visible], .running _, by simp⟩
    | inr pair =>
      cases inspect : p.inspect x with
      | inr r => simp [returnBind, Machine.Steps, Machine.bind, inspect, Round.map] at hs
      | inl a =>
        have next : label = .silent ∧ pair = targetEntry a := by
          simpa [returnBind, Machine.Steps, Machine.bind, inspect, Round.pure, targetEntry] using hs
        obtain ⟨rfl, rfl⟩ := next
        change s = t at hr
        subst t
        exact ⟨0, x, [], .nil _, rfl, .finished x a inspect, fun _ => Nat.zero_lt_succ _⟩
  | finished x a ret => simp [Machine.Steps, return_at p f a] at hs

theorem cleanupBackwardReturns {rank x y b} (related : ReturnRel p rank x y)
    (ret : (returnBind p f).inspect y = .inl b) (s : Store) :
    ∃ x' log, (p.mapReturn f).Path (x, s) log (x', s) ∧
      Machine.Path.visible log = [] ∧ (p.mapReturn f).inspect x' = .inl b := by
  cases related with
  | running x => cases h : p.inspect x <;> simp [returnBind, Machine.bind, h] at ret
  | finished x a source =>
    exact ⟨x, [], .nil _, rfl,
      Machine.mapReturn_returns.mpr ⟨a, source, Sum.inl.inj ((return_at p f a).symm.trans ret)⟩⟩

end Silmaril.Proofs.Semantics.Brookes.Divergence.Simulation.Uniformity
