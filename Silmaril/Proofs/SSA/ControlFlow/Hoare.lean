module

public import Silmaril.SSA.ControlFlow.Hoare.Defs
public import Silmaril.SSA.ControlFlow.Thms

public section
namespace Silmaril.Proofs.SSA.ControlFlow.Hoare
open Silmaril.SSA.ControlFlow
open Silmaril.Logic.Hoare.Fragment
open Silmaril.Semantics.Region

variable {S L E H Y : Type*}

theorem liberal_iff (w : Window S L E H Y) (s : w.Start) (q : Y → Prop) :
    (w.behavior s).liberal q ↔ w.pre q s.val := by
  constructor
  · intro all
    constructor
    · rintro _ es t rfl path
      exact all _ (.inl ⟨es, t, path, rfl⟩)
    · rintro _ es t k rfl path halt
      exact all _ (.inr ⟨es, t, k, path, halt, rfl⟩)
  · rintro ⟨exit, stop⟩ (_ | z) h
    · exact trivial
    · rcases h with ⟨es, t, path, rfl⟩ | ⟨es, t, k, path, halt, rfl⟩
      · exact exit _ _ _ rfl path
      · exact stop _ _ _ _ rfl path halt

theorem progress_iff (w : Window S L E H Y) (s : w.Start) :
    (w.behavior s).progress ↔ Finishes w.system w.support s.val := by
  constructor
  · intro ok
    by_contra bad
    exact ok none bad
  · intro ok obs seen
    cases obs with
    | none => exact (seen ok).elim
    | some z => cases z <;> trivial

theorem total_iff (w : Window S L E H Y) (s : w.Start) (q : Y → Prop) :
    (w.behavior s).total q ↔ w.pre q s.val ∧ Finishes w.system w.support s.val := by
  rw [Behavior.total_iff, liberal_iff, progress_iff]

/-- A successful budget identifies the entire demonic behavior,
including absence of traps and nonprogress. -/
theorem driver_done {A B K} {d : Driver A B L K} (classify : B → Y) {n a b}
    (ok : d.run n a = some b) :
    (Window.ofDriver d classify).behavior ⟨.inl a, trivial⟩ = Behavior.done (classify b) := by
  apply Subtype.ext
  apply Set.ext
  intro z
  change (Window.ofDriver d classify).observes (.inl a) z ↔ z = some (.returned (classify b))
  constructor
  · cases z with
    | none =>
      intro h
      exact (h ((Driver.finishes_iff d a).mpr ⟨n, b, ok⟩)).elim
    | some v =>
      rintro (⟨es, t, path, eq⟩ | ⟨_, _, k, _⟩)
      · obtain ⟨b', m, rfl, rfl, found⟩ := (Driver.exit_iff d a es t).mp path
        cases Driver.run_unique ok found
        exact congrArg some eq.symm
      · exact nomatch k
  · rintro rfl
    exact .inl ⟨[], .inr b, (Driver.exit_iff d a ..).mpr ⟨b, n, rfl, rfl, ok⟩, rfl⟩

end Silmaril.Proofs.SSA.ControlFlow.Hoare
