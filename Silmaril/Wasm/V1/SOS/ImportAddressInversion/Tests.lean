module
public import Silmaril.Wasm.V1.SOS.ImportAddressInversion.Thms
import Silmaril.Wasm.V1.SOS.ImportAddressInversion.Audit
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportAddressInversion.Tests
open ImportFamily ImportAddresses Silmaril.Wasm.Execution.Runtime V1.Execution

-- Same genuine remapped admission, not an identity specialization.
example : (sourceModule exampleLayout ImportBindings.fourBound schedule).start.map (fun x => x.toNat) = some 4 := rfl
example : (prepared exampleLayout ImportBindings.fourBound schedule).start = [.invoke ⟨6⟩] := rfl
example : exampleLayout.slot 0 = 3 ∧ target exampleLayout 0 = ⟨2⟩ ∧ token exampleLayout 0 = 4 := ⟨rfl, rfl, rfl⟩
example : (seed exampleLayout).funcs[4]? = some (.host ⟨[], []⟩ (0 : Fin 6)) := ImportAddresses.prepared_lookup _ _ _ 4
example : prepare? (input exampleLayout) (sourceModule exampleLayout ImportBindings.fourBound schedule) (supplied exampleLayout) =
    some (prepared exampleLayout ImportBindings.fourBound schedule) := ImportAddresses.prepare_exact _ _ _

-- EVERY actual call-prefix step resolves to address2, independently of host token4.
example (d : V1.Execution.Config (Fin 6))
    (hs : Step fixtureHost (body exampleLayout ImportBindings.fourBound schedule [] (seed exampleLayout)) d) :
    d = pending exampleLayout ImportBindings.fourBound 0 [1, 0] [] (seed exampleLayout) := call_successor hs
example : Steps fixtureHost (NoStart.initial (prepared exampleLayout ImportBindings.fourBound schedule))
    (pending exampleLayout ImportBindings.fourBound 0 [1, 0] [] (seed exampleLayout)) := fixture_head_pending
example : Step fixtureHost (pending exampleLayout ImportBindings.fourBound 0 [1, 0] [] (seed exampleLayout))
    (body exampleLayout ImportBindings.fourBound [1, 0] [.int .i32 400, .int .i32 900] (first exampleLayout)) := fixture_head_return

-- Returned adequacy and precise positive-history address/token lookup, not WF/frontier.
example : Adequate fixtureHost fixturePolicy exampleLayout ImportBindings.fourBound schedule := fixture_adequate
example : Lookup fixturePolicy exampleLayout ImportBindings.fourBound schedule := fixture_lookup
example : History fixturePolicy exampleLayout ImportBindings.fourBound schedule [1, 0] rawPrefix (first exampleLayout) := fixture_history
example : Steps fixtureHost (NoStart.initial (prepared exampleLayout ImportBindings.fourBound schedule)) trapSite := fixture_pending
example : target exampleLayout 1 = ⟨4⟩ ∧ token exampleLayout 1 = 0 := ⟨rfl, rfl⟩
example : (first exampleLayout).globals.map GlobalInst.value = [.int .i32 14] := rfl

-- ACTUAL pending inversion: noninitial trap has exact WHOLE config/store, not an erased relation.
example (d : V1.Execution.Config (Fin 6)) : Step fixtureHost trapSite d ↔ d = trapRaw := fixture_trap_step_iff d
example (d : V1.Execution.Config (Fin 6)) (hs : Step fixtureHost trapSite d) :
    d.store = second exampleLayout ∧ d.frame = frame exampleLayout := by
  rw [(fixture_trap_step_iff d).mp hs]
  exact ⟨rfl, rfl⟩
example : trapRaw.code = [.frame 0 (frame exampleLayout) [.label 0 []
    (values [.int .i32 400, .int .i32 900] ++ .trap :: nativeCalls ImportBindings.fourBound [3])]] := rfl
example : (second exampleLayout).globals.map GlobalInst.value = [.int .i32 14, .int .i32 10] := rfl
example : Step fixtureHost trapSite trapRaw := fixture_trap_step
example : Steps fixtureHost (NoStart.initial (prepared exampleLayout ImportBindings.fourBound schedule)) trapRaw := fixture_trap_reached

-- The LOCAL policy-control theorem classifies every actual pending Step, NOT every finite run.
example (d : V1.Execution.Config (Fin 6)) (hs : Step fixtureHost trapSite d) :
    (∃ t q, History fixturePolicy exampleLayout ImportBindings.fourBound schedule [0] (rawPrefix ++ q) t ∧
      d = body exampleLayout ImportBindings.fourBound [0] (rawPrefix ++ q) t) ∨
    (∃ t, ResultPolicy fixturePolicy exampleLayout ImportBindings.fourBound schedule t .trap ∧
      d = trapped exampleLayout rawPrefix tail t) ∨
    (fixtureHost (token exampleLayout 1) (first exampleLayout) [] .diverged ∧ d = trapSite) :=
  pending_control fixture_adequate fixture_lookup fixture_history hs

-- BOTH partial directions actually occur after the same actual trap; neither assumes atomic cleanup.
example : Step fixtureHost trapRaw (trapped exampleLayout [.int .i32 400] tail (second exampleLayout)) := partial_prefix_step
example : Step fixtureHost trapRaw (trapped exampleLayout rawPrefix [] (second exampleLayout)) := partial_tail_step
example : Steps fixtureHost (NoStart.initial (prepared exampleLayout ImportBindings.fourBound schedule))
    (trapped exampleLayout [.int .i32 400] tail (second exampleLayout)) := partial_prefix_reached
example : Steps fixtureHost (NoStart.initial (prepared exampleLayout ImportBindings.fourBound schedule))
    (trapped exampleLayout rawPrefix [] (second exampleLayout)) := partial_tail_reached
example : (trapped exampleLayout [.int .i32 400] tail (second exampleLayout)).code =
    [.frame 0 (frame exampleLayout) [.label 0 [] (values [.int .i32 400] ++ .trap :: nativeCalls ImportBindings.fourBound [3])]] := rfl
example : (trapped exampleLayout rawPrefix [] (second exampleLayout)).code =
    [.frame 0 (frame exampleLayout) [.label 0 [] (values [.int .i32 400, .int .i32 900] ++ [.trap])]] := rfl

-- Supported trap witness is constructive only: no necessity/endpoint iff or global no-D claim.
example : Instantiation fixtureHost (input exampleLayout) (sourceModule exampleLayout ImportBindings.fourBound schedule)
    (supplied exampleLayout) (second exampleLayout) (inst exampleLayout) .trap := fixture_instantiation
example : (second exampleLayout).funcs = (seed exampleLayout).funcs := rfl
example : (second exampleLayout).funcs[0]? = some (.host ⟨[], []⟩ (2 : Fin 6)) := ImportAddresses.unused_addresses.2.2.1
example : (second exampleLayout).funcs[3]? = some (.host ⟨[], []⟩ (5 : Fin 6)) := ImportAddresses.unused_addresses.2.2.2
end Silmaril.Wasm.V1.SOS.ImportAddressInversion.Tests
