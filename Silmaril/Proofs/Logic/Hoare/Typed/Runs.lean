module

public import Silmaril.Logic.Hoare.Typed.Runs.Defs

public section

namespace Silmaril.Logic.Hoare.Typed.Runs.Proofs

open Silmaril.Semantics.Operational

variable {Prog A S E X : Type*} (M : HasRuns (Prog × A) S E X)
  {c : Prog} {q : Set X} {a : A}

theorem all_iff : liberal M c q a ∧ progress M c a ↔
    (∃ s, M.initial (c, a) s) ∧ ¬ M.toHasOpSem.UBReachable (c, a) ∧
      ∀ obs, M.Observes (c, a) obs → returns q obs := by
  constructor
  · rintro ⟨⟨start, safe, post⟩, fin, live⟩
    refine ⟨start, safe, fun obs run => ?_⟩
    cases obs with
    | diverges logs => exact (M.terminates_iff _).mp fin logs run
    | finite log e =>
      cases e with
      | terminal out => exact post log out run
      | blocked => exact (live log).1 run
      | stuck => exact (live log).2 run
  · rintro ⟨start, safe, all⟩
    exact ⟨⟨start, safe, fun log out => all (.finite log (.terminal out))⟩,
      (M.terminates_iff _).mpr fun logs => all (.diverges logs),
      fun log => ⟨all (.finite log .blocked), all (.finite log .stuck)⟩⟩

theorem may_of_all (h : liberal M c q a ∧ progress M c a) : May M c q a := by
  obtain ⟨⟨s, hs⟩, _, all⟩ := (all_iff M).mp h
  obtain ⟨obs, e⟩ := M.semantics.exists_observation s
  exact ⟨obs, ⟨s, hs, e⟩, all obs ⟨s, hs, e⟩⟩

theorem postMono : PostMono (logic M) := by
  constructor
  intro _ _ _ _ _ _ h sub a ha
  obtain ⟨start, safe, post⟩ := h a ha
  refine ⟨start, safe, fun log out run => ?_⟩
  cases out with
  | trap => exact post log .trap run
  | returned x => exact sub (post log (.returned x) run)

theorem may_partial_not_total :
    May choice () Set.univ () ∧
      Plain.PartialCorrectness (logic choice) Set.univ () Set.univ ∧
      ¬ Plain.TotalCorrectness (logic choice) Set.univ () Set.univ := by
  have done : choice.Observes ((), ()) (.finite [] (.terminal (.returned ()))) :=
    ⟨true, rfl, false, .silent ⟨rfl, rfl⟩ (.nil _),
      (fun _ ⟨_, e, _⟩ => Bool.noConfusion e), rfl, rfl⟩
  have spin : choice.Observes ((), ()) (.diverges {[]}) :=
    ⟨true, rfl, Cslib.ωSequence.const true, Cslib.ωSequence.const none,
      rfl, fun _ => ⟨rfl, rfl⟩, visiblePrefixes_of_silent _ (fun _ => rfl)⟩
  refine ⟨⟨_, done, trivial⟩, ?_, ?_⟩
  · intro _ _
    refine ⟨⟨true, rfl⟩, fun ⟨_, _, _, _, ub⟩ => ub, ?_⟩
    rintro _ _ ⟨_, _, _, _, _, _, rfl⟩
    trivial
  · exact fun h => (choice.terminates_iff _).mp (h.2 () trivial).1 _ spin

end Silmaril.Logic.Hoare.Typed.Runs.Proofs
