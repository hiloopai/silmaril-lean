module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.Simulation.Defs
public import Silmaril.Semantics.Brookes.Divergence.Simulation.Thms

public section

namespace Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.Simulation

open Silmaril.Isotope
open Silmaril.Isotope.BrookesLetParIter
open Silmaril.Isotope.BrookesLetParIter.Divergence
open Silmaril.Semantics.Brookes.Divergence

variable {A B : Type} (a : A) (f : A → Lowered B)

private abbrev bound := (Lowered.returning a).bind f

private def enter (y : (f a).Control) : (bound a f).Control :=
  .inr ⟨a, y⟩

private theorem dispatch_iff {label : Label Store} {x : (bound a f).Control} :
    (bound a f).machine.Steps (bound a f).entry label x ↔
      label = .silent ∧ x = enter a f (f a).entry :=
  Iff.rfl

private theorem entered_steps {y : (f a).Control} {label : Label Store} {x : (bound a f).Control} :
    (bound a f).machine.Steps (enter a f y) label x ↔
      ∃ z, (f a).machine.Steps y label z ∧ enter a f z = x := by
  cases h : (f a).machine.inspect y with
  | inl _ =>
      simp [bound, Lowered.bind, enter, Machine.Steps, Machine.bind, Machine.indexed, h]
  | inr _ =>
      simp only [bound, Lowered.bind, enter, Machine.Steps, Machine.bind, Machine.indexed, h,
        Sum.map_inr, Round.map]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨z, hz, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨a, z⟩, ⟨z, hz, rfl⟩, rfl⟩

private theorem entered_returns {y : (f a).Control} {b : B} :
    (bound a f).machine.inspect (enter a f y) = .inl b ↔
      (f a).machine.inspect y = .inl b := by
  cases h : (f a).machine.inspect y <;>
    simp [bound, Lowered.bind, enter, Machine.bind, Machine.indexed, h]

private inductive Dispatch : Nat → (bound a f).Control → (f a).Control → Prop where
  | pending : Dispatch 1 (bound a f).entry (f a).entry
  | entered (y) : Dispatch 0 (enter a f y) y

private def skipDispatch :
    Machine.WeakSimulation.{0, 0, 0, 0, 0} (bound a f).machine (f a).machine where
  Rank := Nat
  decrease := (· < ·)
  wellFounded := Nat.lt_wfRel.wf
  relates := Dispatch a f
  step := by
    intro _ _ _ _ label s t related hs hr
    cases related with
    | pending =>
        obtain ⟨rfl, rfl⟩ := (dispatch_iff a f).mp hs
        change s = t at hr
        subst t
        exact ⟨0, _, [], .nil _, rfl, .entered _, fun _ => Nat.zero_lt_one⟩
    | entered y =>
        obtain ⟨z, hz, rfl⟩ := (entered_steps a f).mp hs
        exact ⟨0, z, [(label, (z, t))], .cons hz hr (.nil _),
          List.append_nil _, .entered z, fun empty => by cases empty⟩
  returns := by
    intro _ _ _ _ related h s
    cases related with
    | pending => cases h
    | entered => exact ⟨_, [], .nil _, rfl, (entered_returns a f).mp h⟩

private def insertDispatch :
    Machine.WeakSimulation.{0, 0, 0, 0, 0} (f a).machine (bound a f).machine where
  Rank := Nat
  decrease := (· < ·)
  wellFounded := Nat.lt_wfRel.wf
  relates := fun n y x => Dispatch a f n x y
  step := by
    intro _ y _ z label s t related hz hr
    have hbody := (entered_steps a f).mpr ⟨z, hz, rfl⟩
    cases related with
    | pending =>
        have hd := (dispatch_iff a f).mpr ⟨rfl, rfl⟩
        exact ⟨0, enter a f z, [(.silent, (enter a f (f a).entry, s)), (label, (enter a f z, t))],
          .cons hd rfl (.cons hbody hr (.nil _)), List.append_nil _, .entered z,
          fun empty => by cases empty⟩
    | entered y =>
        exact ⟨0, enter a f z, [(label, (enter a f z, t))], .cons hbody hr (.nil _),
          List.append_nil _, .entered z, fun empty => by cases empty⟩
  returns := by
    intro _ y _ b related hb s
    have h := (entered_returns a f).mpr hb
    cases related with
    | pending =>
        have hd := (dispatch_iff a f).mpr ⟨rfl, rfl⟩
        exact ⟨_, _, .cons hd rfl (.nil _), rfl, h⟩
    | entered y => exact ⟨_, [], .nil _, rfl, h⟩

theorem returning_bind_mutuallySimulates : ((Lowered.returning a).bind f).MutuallySimulates (f a) :=
  ⟨⟨skipDispatch a f, (1 : Nat), .pending⟩, ⟨insertDispatch a f, (1 : Nat), .pending⟩⟩

end Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.Simulation
