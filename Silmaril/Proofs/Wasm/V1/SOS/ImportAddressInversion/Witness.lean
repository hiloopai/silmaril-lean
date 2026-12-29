module
public import Silmaril.Wasm.V1.SOS.ImportAddressInversion.Defs
import Silmaril.Proofs.Wasm.V1.SOS.ImportAddressInversion.Local
import Silmaril.Proofs.Wasm.V1.SOS.ImportAddressInversion.Progress
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportAddressInversion.Proofs
open ImportFamily ImportAddresses Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime V1.Execution

theorem fixture_adequate : Adequate fixtureHost fixturePolicy exampleLayout ImportBindings.fourBound schedule := actual_adequate _ _ _ _
theorem fixture_lookup : Lookup fixturePolicy exampleLayout ImportBindings.fourBound schedule :=
  ImportAddresses.runtime_lookup exampleLayout pairTrapReply ImportBindings.fourBound schedule

theorem fixture_head_pending : Steps fixtureHost (NoStart.initial (prepared exampleLayout ImportBindings.fourBound schedule))
    (pending exampleLayout ImportBindings.fourBound 0 [1, 0] [] (seed exampleLayout)) :=
  pending_reached fixture_adequate fixture_lookup .initial

theorem fixture_head_return : Step fixtureHost
    (pending exampleLayout ImportBindings.fourBound 0 [1, 0] [] (seed exampleLayout))
    (body exampleLayout ImportBindings.fourBound [1, 0] rawPrefix (first exampleLayout)) :=
  (pending_step_iff fixtureHost exampleLayout ImportBindings.fourBound 0 [1, 0] [] (seed exampleLayout)
    (fixture_lookup _ _ _ _ .initial) _).mpr (.inl ⟨first exampleLayout, rawPrefix, ⟨rfl, rfl⟩, rfl⟩)

theorem fixture_history : History fixturePolicy exampleLayout ImportBindings.fourBound schedule [1, 0] rawPrefix (first exampleLayout) :=
  .values (q := rawPrefix) .initial ⟨rfl, rfl⟩
theorem fixture_pending : Steps fixtureHost (NoStart.initial (prepared exampleLayout ImportBindings.fourBound schedule)) trapSite :=
  pending_reached fixture_adequate fixture_lookup fixture_history

theorem fixture_trap_step : Step fixtureHost trapSite trapRaw :=
  (pending_step_iff fixtureHost exampleLayout ImportBindings.fourBound 1 [0] rawPrefix (first exampleLayout)
    (fixture_lookup _ _ _ _ fixture_history) _).mpr (.inr (.inl ⟨second exampleLayout, ⟨rfl, rfl⟩, rfl⟩))

/-- Exhaustive ONLY at this actual noninitial pending site, not a global endpoint classifier. -/
theorem fixture_trap_step_iff (d : V1.Execution.Config (Fin 6)) : Step fixtureHost trapSite d ↔ d = trapRaw := by
  constructor
  · intro hs
    rcases (pending_step_iff fixtureHost exampleLayout ImportBindings.fourBound 1 [0] rawPrefix (first exampleLayout)
      (fixture_lookup _ _ _ _ fixture_history) d).mp hs with ⟨t, q, hr, he⟩ | ⟨t, hr, he⟩ | ⟨hd, he⟩
    · have heR : Host.Outcome.returned t (.values q : NativeResult) = .returned (second exampleLayout) (.trap : NativeResult) := hr.2
      cases (Host.Outcome.returned.inj heR).2
    · have heR : Host.Outcome.returned t (.trap : NativeResult) = .returned (second exampleLayout) (.trap : NativeResult) := hr.2
      have ht := (Host.Outcome.returned.inj heR).1
      subst t
      exact he
    · have heD : Host.Outcome.diverged = Host.Outcome.returned (second exampleLayout) (.trap : NativeResult) := hd.2
      cases heD
  · rintro rfl
    exact fixture_trap_step

theorem fixture_trap_reached : Steps fixtureHost (NoStart.initial (prepared exampleLayout ImportBindings.fourBound schedule)) trapRaw :=
  fixture_pending.tail fixture_trap_step

theorem partial_prefix_step : Step fixtureHost trapRaw
    (trapped exampleLayout [.int .i32 400] tail (second exampleLayout)) := by
  have hs := Step.frame (Step.label (Step.context (Step.pure (host := fixtureHost) (second exampleLayout) (frame exampleLayout)
    (.trapValues (.int .i32 900) [] [])) [.int .i32 400] tail) 0 []) 0 (frame exampleLayout)
  simpa [trapRaw, trapped, ImportAddresses.wrap, rawPrefix, values] using hs

theorem partial_tail_step : Step fixtureHost trapRaw (trapped exampleLayout rawPrefix [] (second exampleLayout)) := by
  have hs := Step.frame (Step.label (Step.context (Step.pure (host := fixtureHost) (second exampleLayout) (frame exampleLayout)
    (.trapTail (.source (.call (index ImportBindings.fourBound (exampleLayout.slot 0)))) [])) rawPrefix []) 0 []) 0 (frame exampleLayout)
  simpa [trapRaw, trapped, ImportAddresses.wrap, tail, physical, nativeCalls, List.append_assoc] using hs

theorem partial_prefix_reached : Steps fixtureHost (NoStart.initial (prepared exampleLayout ImportBindings.fourBound schedule))
    (trapped exampleLayout [.int .i32 400] tail (second exampleLayout)) := fixture_trap_reached.tail partial_prefix_step

theorem partial_tail_reached : Steps fixtureHost (NoStart.initial (prepared exampleLayout ImportBindings.fourBound schedule))
    (trapped exampleLayout rawPrefix [] (second exampleLayout)) := fixture_trap_reached.tail partial_tail_step

theorem fixture_instantiation : Instantiation fixtureHost (input exampleLayout) (sourceModule exampleLayout ImportBindings.fourBound schedule)
    (supplied exampleLayout) (second exampleLayout) (inst exampleLayout) .trap :=
  trap_instantiation fixture_adequate fixture_lookup fixture_history ⟨rfl, rfl⟩
end Silmaril.Wasm.V1.SOS.ImportAddressInversion.Proofs
