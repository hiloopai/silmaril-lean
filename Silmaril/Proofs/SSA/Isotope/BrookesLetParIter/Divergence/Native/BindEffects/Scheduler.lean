module

public import Silmaril.Semantics.Brookes.Divergence.Composition.Defs
public import Silmaril.Semantics.Brookes.Divergence.Simulation.Defs

/-! A constant return adds one silent dispatch into a selected machine. -/

public section

namespace Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.BindEffects

open Silmaril.Semantics.Brookes.Divergence

universe u v w y

variable {Store : Type u} {A : Type v} {B : Type w} {Y : A → Type y}
variable (family : (a : A) → Machine Store (Y a) B) (entry : (a : A) → Y a)

private abbrev withReturn (a : A) : Machine Store (Unit ⊕ Sigma Y) B :=
  (Machine.returning a).bind (Machine.indexed family) (fun b => ⟨b, entry b⟩)

private inductive Phase {a : A} (start : Y a) : Nat → Unit ⊕ Sigma Y → Y a → Prop
  | pending : Phase start 1 (.inl ()) start
  | active (x : Y a) : Phase start 0 (.inr ⟨a, x⟩) x

private theorem active_step {a : A} {x : Y a} {label next} :
    (withReturn family entry a).Steps (.inr ⟨a, x⟩) label next ↔
      ∃ y, (family a).Steps x label y ∧ Sum.inr ⟨a, y⟩ = next := by
  cases view : (family a).inspect x with
  | inl b =>
    simp [withReturn, Machine.Steps, Machine.bind, Machine.indexed, view]
  | inr round =>
    simp only [withReturn, Machine.Steps, Machine.bind, Machine.indexed, view, Sum.map, Sum.elim,
      Function.comp_apply, Round.map]
    constructor
    · rintro ⟨_, ⟨y, step, rfl⟩, rfl⟩
      exact ⟨y, step, rfl⟩
    · rintro ⟨y, step, rfl⟩
      exact ⟨⟨a, y⟩, ⟨y, step, rfl⟩, rfl⟩

private theorem active_return {a : A} {x : Y a} {b : B} :
    (withReturn family entry a).inspect (.inr ⟨a, x⟩) = .inl b ↔
      (family a).inspect x = .inl b := by
  cases view : (family a).inspect x <;>
    simp [withReturn, Machine.bind, Machine.indexed, view]

private theorem dispatch (a : A) :
    (withReturn family entry a).Steps (.inl ()) .silent (.inr ⟨a, entry a⟩) :=
  ⟨rfl, rfl⟩

private def forward (a : A) :
    Machine.WeakSimulation.{u, w, max v y, y, 0} (withReturn family entry a) (family a) where
  Rank := Nat
  decrease := (· < ·)
  wellFounded := Nat.lt_wfRel.wf
  relates := Phase (entry a)
  step := by
    intro _ _ _ next label s t related hs realizes
    cases related with
    | pending =>
      change label = .silent ∧ next = .inr ⟨a, entry a⟩ at hs
      obtain ⟨rfl, rfl⟩ := hs
      change s = t at realizes
      subst t
      exact ⟨0, _, [], .nil _, rfl, .active _, fun _ => Nat.zero_lt_one⟩
    | active x =>
      obtain ⟨y, move, rfl⟩ := (active_step family entry).mp hs
      exact ⟨0, y, [_], .cons move realizes (.nil _), List.append_nil _, .active _, by simp⟩
  returns := by
    intro _ _ _ b related returned s
    cases related with
    | pending => cases returned
    | active _ => exact ⟨_, [], .nil _, rfl, (active_return family entry).mp returned⟩

private def backward (a : A) :
    Machine.WeakSimulation.{u, w, y, max v y, 0} (family a) (withReturn family entry a) where
  Rank := Nat
  decrease := (· < ·)
  wellFounded := Nat.lt_wfRel.wf
  relates := fun rank x y => Phase (entry a) rank y x
  step := by
    intro _ _ _ next label s t related hs realizes
    have move {x : Y a} (h : (family a).Steps x label next) :
        (withReturn family entry a).Steps (.inr ⟨a, x⟩) label (.inr ⟨a, next⟩) :=
      (active_step family entry).mpr ⟨next, h, rfl⟩
    cases related with
    | pending =>
      exact ⟨0, _, [_, _], .cons (dispatch family entry a) rfl (.cons (move hs) realizes (.nil _)),
        List.append_nil _, .active _, by simp⟩
    | active _ =>
      exact ⟨0, _, [_], .cons (move hs) realizes (.nil _), List.append_nil _, .active _, by simp⟩
  returns := by
    intro _ _ _ b related returned s
    cases related with
    | pending =>
      exact ⟨_, [_], .cons (dispatch family entry a) rfl (.nil _), rfl,
        (active_return family entry).mpr returned⟩
    | active _ =>
      exact ⟨_, [], .nil _, rfl, (active_return family entry).mpr returned⟩

theorem compare_returning_bind (a : A) :
    let p := (Machine.returning a).bind (Machine.indexed family) (fun b => ⟨b, entry b⟩)
    (∃ sim : Machine.WeakSimulation.{u, w, max v y, y, 0} p (family a),
      ∃ rank, sim.relates rank (.inl ()) (entry a)) ∧
    (∃ sim : Machine.WeakSimulation.{u, w, y, max v y, 0} (family a) p,
      ∃ rank, sim.relates rank (entry a) (.inl ())) :=
  ⟨⟨forward family entry a, (1 : Nat), .pending⟩,
    ⟨backward family entry a, (1 : Nat), .pending⟩⟩

end Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.BindEffects
