module

public import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Invariant

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Proofs

open Silmaril.X86.MemoryModel.Tso RaceUB
variable {X : Type} [SSA.Nom.Nominal Nat X] {root lock : Nat}

variable {x y : RawState X} {z : Tick}
private theorem unique {t : Nat} {cmd : Cmd V2.X86.x86Config}
    {b : Reply V2.X86.x86Config cmd} {e f : XEvent Nat}
    (h : Control.Observes t cmd b e) (g : Control.Observes t cmd b f) : e = f := by
  cases h <;> cases g <;> rfl

theorem annotate_step (inv : Invariant root lock x) (step : (Protocol.schedule (raw root)).Tr x z y) :
    Invariant root lock y ∧
      (Protocol.schedule (MixedScheduler.program root)).Tr (annotate lock x) z (annotate lock y) := by
  obtain ⟨s, w⟩ := x
  obtain ⟨r, v⟩ := y
  cases z with
  | env => exact step.1.2.elim
  | silent =>
    obtain ⟨⟨go, eq⟩, live⟩ := step
    change w = v at eq
    subst v
    exact ⟨local_preserves inv go, ⟨⟨go, rfl⟩, rfl⟩, live⟩
  | effect t a =>
    obtain ⟨cmd, b, ctrl, offers⟩ := step.1
    cases cmd with
    | inl c =>
      cases a with
      | sync => exact offers.elim
      | mem e =>
        obtain ⟨_, hw, obs⟩ := offers
        change v = w at hw
        subst v
        obtain ⟨g, act, issue⟩ := ctrl
        cases unique act obs
        have own := access inv issue
        refine ⟨mem_preserves inv issue, ⟨.inl c, b, ⟨_, obs, issue, rfl, ?_⟩, ?_⟩, trivial⟩
        · intro u _; simp [annotate, MixedScheduler.ownerRights, own]
        · exact ⟨by assumption, rfl, obs⟩
    | inr op =>
      obtain ⟨rfl, ready⟩ := offers
      have tr := MixedScheduler.mutex_transfer (lock := fun _ => lock)
        (a := .sync t op) trivial ready
      exact ⟨sync_preserves inv ctrl ready, ⟨.inr op, b, ⟨ctrl, tr⟩, rfl, ready⟩, trivial⟩

theorem forget_step
    (step : (Protocol.schedule (MixedScheduler.program root)).Tr (annotate lock x) z (annotate lock y)) :
    (Protocol.schedule (raw root)).Tr x z y := by
  cases z with
  | env => exact step.1.2.elim
  | silent => exact ⟨⟨step.1.1.1, step.1.2⟩, step.2⟩
  | effect t a =>
    obtain ⟨cmd, b, go, offer⟩ := step.1
    refine ⟨⟨cmd, b, ?_, offer⟩, trivial⟩
    cases cmd with
    | inl => obtain ⟨e, obs, st, _⟩ := go; exact ⟨e, obs, st⟩
    | inr => exact go.1

theorem discipline : MixedScheduler.LockDiscipline (raw (X := X) root)
    (fun _ => lock) (Invariant root lock) := by
  refine ⟨fun inv step => (annotate_step inv step).1, ?_⟩
  intro x t e y inv step _ _
  have issue := (MixedScheduler.effect (annotate_step inv step).2).1
  exact access inv issue

theorem program_drf {S : Type} (inv : Invariant root lock x) (step : S → Action Nat → S → Prop)
    (p : Policy) (m : S) : ¬ Fault (Protocol.schedule (raw root)) id p step x m := by
  exact MixedScheduler.mutex_no_fault discipline inv step p m

theorem annotate_path {q : Nat → RawState X} {k : Nat → Tick} (start : Invariant root lock (q 0)) :
    (∀ n, (Protocol.schedule (raw root)).Tr (q n) (k n) (q (n + 1))) ↔
      ControlPath root (fun n => annotate lock (q n)) k := by
  constructor
  · intro h
    have inv (n : Nat) : Invariant root lock (q n) := by
      induction n with
      | zero => exact start
      | succ n ih => exact (annotate_step ih (h n)).1
    exact fun n => (annotate_step (inv n) (h n)).2
  · exact fun h n => forget_step (h n)

theorem annotate_prefix {es : List (Action Nat)} (start : Invariant root lock x)
    (sched : Visible.Runs (Protocol.schedule (raw root)) x es y) :
    Invariant root lock y ∧ MixedScheduler.Scheduled root (annotate lock x) es (annotate lock y) := by
  obtain ⟨zs, path, rfl⟩ := sched
  suffices h : Invariant root lock y ∧
      (Protocol.schedule (MixedScheduler.program root)).MTr (annotate lock x) zs (annotate lock y) from
    ⟨h.1, zs, h.2, rfl⟩
  induction path with
  | refl => exact ⟨start, .refl⟩
  | stepL go _ ih =>
    obtain ⟨inv, st⟩ := annotate_step start go
    obtain ⟨done, more⟩ := ih inv
    exact ⟨done, .stepL st more⟩

end Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Proofs
