module
public import Silmaril.Wasm.V1.SOS.ImportAddressInversion.Defs
import Silmaril.Proofs.Wasm.V1.SOS.ImportAddressInversion.Local
import Silmaril.Proofs.Wasm.V1.SOS.ImportAddressInversion.Progress
import Silmaril.Proofs.Wasm.V1.SOS.ImportAddressInversion.Witness
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportAddressInversion
section
open ImportFamily ImportAddresses Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime V1.Execution
variable {m n l : Nat}

/-- Reuse #10134's genuinely generic call inversion, not its canonical-frame controller. -/

theorem call_successor {a : Layout m n l} {host : NativeHost l} {hn : Bound n} {i : Fin m}
    {remaining : List (Fin m)} {p : Values} {s : NativeStore l} {d : V1.Execution.Config (Fin l)}
    (hs : Step host (body a hn (i :: remaining) p s) d) : d = pending a hn i remaining p s :=
  Proofs.call_successor hs

theorem pending_step_iff {m n l : Nat} (host : NativeHost l) (a : Layout m n l) (hn : Bound n) (i : Fin m)
    (remaining : List (Fin m)) (p : Values) (s : NativeStore l)
    (hf : s.funcs[(target a i).value]? = some (.host ⟨[], []⟩ (token a i))) (d : V1.Execution.Config (Fin l)) :
    Step host (pending a hn i remaining p s) d ↔
      (∃ t q, host (token a i) s [] (.returned t (.values q)) ∧ d = body a hn remaining (p ++ q) t) ∨
      (∃ t, host (token a i) s [] (.returned t .trap) ∧ d = trapped a p (nativeCalls hn (physical a remaining)) t) ∨
      (host (token a i) s [] .diverged ∧ d = pending a hn i remaining p s) :=
  Proofs.pending_step_iff host a hn i remaining p s hf d

theorem pending_control {a : Layout m n l} {host : NativeHost l} {R : Policy m l} {hn : Bound n} {schedule : List (Fin m)}
    (ha : Adequate host R a hn schedule) (hl : Lookup R a hn schedule)
    {i : Fin m} {remaining : List (Fin m)} {p : Values} {s : NativeStore l}
    (hh : History R a hn schedule (i :: remaining) p s) {d : V1.Execution.Config (Fin l)}
    (hs : Step host (pending a hn i remaining p s) d) :
    (∃ t q, History R a hn schedule remaining (p ++ q) t ∧ d = body a hn remaining (p ++ q) t) ∨
    (∃ t, ResultPolicy R a hn schedule t .trap ∧ d = trapped a p (nativeCalls hn (physical a remaining)) t) ∨
    (host (token a i) s [] .diverged ∧ d = pending a hn i remaining p s) :=
  Proofs.pending_control ha hl hh hs

end
section
open ImportFamily ImportAddresses Silmaril.Wasm.Execution.Runtime V1.Execution
variable {m n l : Nat} {a : Layout m n l} {host : NativeHost l} {R : Policy m l} {hn : Bound n} {schedule : List (Fin m)}


theorem history_native_iff (ha : Adequate host R a hn schedule) {remaining : List (Fin m)} {p : Values} {s : NativeStore l} :
    History R a hn schedule remaining p s ↔ ImportAddresses.History a host hn schedule remaining p s :=
  Proofs.history_native_iff ha

theorem native_lookup (ha : Adequate host R a hn schedule) (hl : Lookup R a hn schedule) :
    ImportAddresses.Lookup a host hn schedule :=
  Proofs.native_lookup ha hl

theorem history_reached (ha : Adequate host R a hn schedule) (hl : Lookup R a hn schedule)
    {remaining : List (Fin m)} {p : Values} {s : NativeStore l} (hh : History R a hn schedule remaining p s) :
    Steps host (NoStart.initial (prepared a hn schedule)) (body a hn remaining p s) :=
  Proofs.history_reached ha hl hh

theorem pending_reached (ha : Adequate host R a hn schedule) (hl : Lookup R a hn schedule)
    {i : Fin m} {remaining : List (Fin m)} {p : Values} {s : NativeStore l} (hh : History R a hn schedule (i :: remaining) p s) :
    Steps host (NoStart.initial (prepared a hn schedule)) (pending a hn i remaining p s) :=
  Proofs.pending_reached ha hl hh

theorem trap_reached (ha : Adequate host R a hn schedule) (hl : Lookup R a hn schedule)
    {i : Fin m} {remaining : List (Fin m)} {p : Values} {s t : NativeStore l}
    (hh : History R a hn schedule (i :: remaining) p s) (hr : R i s .trap t) :
    Steps host (NoStart.initial (prepared a hn schedule)) (trapped a p (nativeCalls hn (physical a remaining)) t) :=
  Proofs.trap_reached ha hl hh hr

theorem trap_instantiation (ha : Adequate host R a hn schedule) (hl : Lookup R a hn schedule)
    {i : Fin m} {remaining : List (Fin m)} {p : Values} {s t : NativeStore l}
    (hh : History R a hn schedule (i :: remaining) p s) (hr : R i s .trap t) :
    Instantiation host (input a) (sourceModule a hn schedule) (supplied a) t (inst a) .trap :=
  Proofs.trap_instantiation ha hl hh hr

theorem actual_adequate (host : NativeHost l) (a : Layout m n l) (hn : Bound n) (schedule : List (Fin m)) :
    Adequate host (replies a host) a hn schedule :=
  Proofs.actual_adequate host a hn schedule

end
section
open ImportFamily ImportAddresses Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime V1.Execution


theorem fixture_adequate : Adequate fixtureHost fixturePolicy exampleLayout ImportBindings.fourBound schedule :=
  Proofs.fixture_adequate

theorem fixture_lookup : Lookup fixturePolicy exampleLayout ImportBindings.fourBound schedule :=
  Proofs.fixture_lookup

theorem fixture_head_pending : Steps fixtureHost (NoStart.initial (prepared exampleLayout ImportBindings.fourBound schedule))
    (pending exampleLayout ImportBindings.fourBound 0 [1, 0] [] (seed exampleLayout)) :=
  Proofs.fixture_head_pending

theorem fixture_head_return : Step fixtureHost
    (pending exampleLayout ImportBindings.fourBound 0 [1, 0] [] (seed exampleLayout))
    (body exampleLayout ImportBindings.fourBound [1, 0] rawPrefix (first exampleLayout)) :=
  Proofs.fixture_head_return

theorem fixture_history : History fixturePolicy exampleLayout ImportBindings.fourBound schedule [1, 0] rawPrefix (first exampleLayout) :=
  Proofs.fixture_history

theorem fixture_pending : Steps fixtureHost (NoStart.initial (prepared exampleLayout ImportBindings.fourBound schedule)) trapSite :=
  Proofs.fixture_pending

theorem fixture_trap_step : Step fixtureHost trapSite trapRaw :=
  Proofs.fixture_trap_step

theorem fixture_trap_step_iff (d : V1.Execution.Config (Fin 6)) : Step fixtureHost trapSite d ↔ d = trapRaw :=
  Proofs.fixture_trap_step_iff d

theorem fixture_trap_reached : Steps fixtureHost (NoStart.initial (prepared exampleLayout ImportBindings.fourBound schedule)) trapRaw :=
  Proofs.fixture_trap_reached

theorem partial_prefix_step : Step fixtureHost trapRaw
    (trapped exampleLayout [.int .i32 400] tail (second exampleLayout)) :=
  Proofs.partial_prefix_step

theorem partial_tail_step : Step fixtureHost trapRaw (trapped exampleLayout rawPrefix [] (second exampleLayout)) :=
  Proofs.partial_tail_step

theorem partial_prefix_reached : Steps fixtureHost (NoStart.initial (prepared exampleLayout ImportBindings.fourBound schedule))
    (trapped exampleLayout [.int .i32 400] tail (second exampleLayout)) :=
  Proofs.partial_prefix_reached

theorem partial_tail_reached : Steps fixtureHost (NoStart.initial (prepared exampleLayout ImportBindings.fourBound schedule))
    (trapped exampleLayout rawPrefix [] (second exampleLayout)) :=
  Proofs.partial_tail_reached

theorem fixture_instantiation : Instantiation fixtureHost (input exampleLayout) (sourceModule exampleLayout ImportBindings.fourBound schedule)
    (supplied exampleLayout) (second exampleLayout) (inst exampleLayout) .trap :=
  Proofs.fixture_instantiation

end
end Silmaril.Wasm.V1.SOS.ImportAddressInversion
