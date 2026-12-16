module

public import Silmaril.SSA.ControlFlow.Hoare.Defs
public import Silmaril.SSA.ControlFlow.Thms
public import Silmaril.SSA.ControlFlow.Regions.Thms

public section
namespace Silmaril.Proofs.SSA.ControlFlow.Hoare
open Silmaril.SSA.ControlFlow
open Silmaril.Logic.Hoare.Fragment
open Silmaril.Semantics.Region

variable {S L E H Y : Type*}

/-- Use a sound CFG overapproximation for the normal boundary.
Reachable halts must satisfy their own postcondition. -/
theorem pre_of_tracks {G : Type*} [RegionParser G L] (g : G) (w : Window S L E H Y)
    (same : w.support = (· ∈ (RegionParser.flat g).internal))
    {inv : S → Prop} (tracks : RegionParser.Tracks g w.system inv) (closed : RegionParser.ClosedExits g)
    {s : S} (admit : inv s) (q : Y → Prop)
    (normal : ∀ es t, w.system.pc t ∈ (RegionParser.flat g).exits →
      Behavior.accepts False True q (some (w.normal (w.system.pc t) es t)))
    (halted : ∀ es t k, Inside w.system w.support s es t → w.system.halt t k →
      Behavior.accepts False True q (some (w.halted k es t))) :
    w.pre q s := by
  constructor
  · rintro _ es t rfl path
    rw [same] at path
    exact normal es t (RegionParser.first_exit_sound tracks closed _ _ _ admit path)
  · rintro _ es t k rfl path stop
    exact halted es t k path stop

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

/-- A concrete first exit in a deterministic system, classified as a
return, identifies the entire behavior even in the presence of cycles. -/
theorem done_of_exit (w : Window S L E H Y) (det : DeterministicSteps w.system)
    (s : w.Start) {es t y} (path : FirstExit w.system w.support s.val es t)
    (returns : w.normal (w.system.pc t) es t = .returned y) :
    w.behavior s = Behavior.done y := by
  obtain ⟨fin, exits, halts⟩ := determines_exit det path
  apply Subtype.ext
  apply Set.ext
  intro z
  change w.observes s.val z ↔ z = some (.returned y)
  constructor
  · cases z with
    | none => exact fun h => (h fin).elim
    | some v =>
      rintro (⟨fs, u, other, eq⟩ | ⟨fs, u, k, pre, stop, _⟩)
      · obtain ⟨rfl, rfl⟩ := exits fs u other
        exact congrArg some (eq.symm.trans returns)
      · exact (halts fs u k pre stop).elim
  · rintro rfl
    exact .inl ⟨es, t, path, returns⟩

/-- A successful budget identifies the entire demonic behavior,
including absence of traps and nonprogress. -/
theorem driver_done {A B K} {d : Driver A B L K} (classify : B → Y) {n a b}
    (ok : d.run n a = some b) :
    (Window.ofDriver d classify).behavior ⟨.inl a, trivial⟩ = Behavior.done (classify b) := by
  have path := (Driver.exit_iff d a [] (.inr b)).mpr ⟨b, n, rfl, rfl, ok⟩
  exact done_of_exit _ (Driver.deterministic d) _ path rfl

end Silmaril.Proofs.SSA.ControlFlow.Hoare
