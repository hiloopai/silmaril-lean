module
public import Silmaril.Wasm.V1.SOS.ImportFamilyNativeFinite.Defs
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeFinite.Local
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeFinite.Calls
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeFinite.Cleanup
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeFinite.Results
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamilyNativeFinite.Proofs
open ImportFamily Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime V1.Execution

theorem next {k : Nat} {host : NativeHost k} {R : Policy k} {hk : Bound k} {schedule : List (Fin k)}
    (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule) {c : Control k}
    (hadm : Admitted R hk schedule c) {d : V1.Execution.Config (Fin k)}
    (hs : Step host (config hk schedule c) d) :
    ∃ c' : Control k, d = config hk schedule c' ∧ Admitted R hk schedule c' := by
  cases c with
  | entry => exact ⟨.body schedule [] (prepared hk schedule).store, entry_successor hs, .initial⟩
  | body remaining p s =>
    cases remaining with
    | nil => exact ⟨.frame s (.values p), body_nil_successor hs, .values hadm⟩
    | cons i remaining => exact ⟨.parked i remaining p s, body_call_successor hs, hadm⟩
  | parked i remaining p s => exact parked_next ha hl hadm hs
  | trapped p tail s =>
    rcases trapped_successor hs with ⟨q, rest, he⟩ | he
    · exact ⟨.trapped q rest s, he, hadm⟩
    · exact ⟨.frame s .trap, he, hadm⟩
  | frame s r =>
    obtain ⟨hr, he⟩ := frame_successor hs
    exact ⟨.done s r, he, hadm, hr⟩
  | done s r => exact (result_no_step hs).elim

theorem reachable {k : Nat} {host : NativeHost k} {R : Policy k} {hk : Bound k} {schedule : List (Fin k)}
    (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule) {d : V1.Execution.Config (Fin k)}
    (hs : Steps host (NoStart.initial (prepared hk schedule)) d) :
    ∃ c : Control k, d = config hk schedule c ∧ Admitted R hk schedule c := by
  induction hs with
  | refl => exact ⟨.entry, rfl, trivial⟩
  | tail _ hs ih =>
    obtain ⟨c, rfl, hadm⟩ := ih
    exact next ha hl hadm hs

theorem result_injective {r q : NativeResult} (he : result r = result q) : r = q := by
  have hd := congrArg firstRedex he
  cases r with
  | trap =>
    cases q with
    | trap => rfl
    | values ws => simp [result, firstRedex_cons, asValue?] at hd
  | values vs =>
    cases q with
    | trap => simp [result, firstRedex_cons, asValue?] at hd
    | values ws =>
      have hv : Function.Injective (fun v : Value => (value v : Admin)) := by
        intro v w he
        have hh := congrArg asValue? he
        simpa using hh
      have he' : vs = ws := (List.map_inj_right hv).mp (by simpa [result, values] using he)
      exact congrArg Result.values he'

theorem result_control {k : Nat} {R : Policy k} {hk : Bound k} {schedule : List (Fin k)}
    {c : Control k} {r : NativeResult} (ha : Admitted R hk schedule c)
    (hc : (config hk schedule c).code = result r) :
    ∃ s, c = .done s r ∧ ResultPolicy R hk schedule s r ∧ CallerStart.VoidResult r := by
  have hd := congrArg firstRedex hc
  cases c with
  | done s q =>
    have he : q = r := result_injective hc
    subst q
    exact ⟨s, rfl, ha⟩
  | entry => cases r <;> simp [config, NoStart.initial, prepared, result, firstRedex_cons, asValue?] at hd
  | body remaining p s => cases r <;> simp [config, nativeBody, nativeWrap, result, firstRedex_cons, asValue?] at hd
  | parked i remaining p s => cases r <;> simp [config, parked, nativeWrap, result, firstRedex_cons, asValue?] at hd
  | trapped p tail s => cases r <;> simp [config, trapped, nativeWrap, result, firstRedex_cons, asValue?] at hd
  | frame s q => cases r <;> simp [config, nativeResultFrame, result, firstRedex_cons, asValue?] at hd

/-- Standalone necessity from arbitrary ACTUAL native Steps; entire final native configuration preserved. -/
theorem finishes_only {k : Nat} {host : NativeHost k} {R : Policy k} {hk : Bound k} {schedule : List (Fin k)}
    (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule) {d : V1.Execution.Config (Fin k)}
    {r : NativeResult} (hs : Steps host (NoStart.initial (prepared hk schedule)) d)
    (hc : d.code = result r) :
    ∃ t, ResultPolicy R hk schedule t r ∧ CallerStart.VoidResult r ∧ d = nativeDone t r := by
  obtain ⟨c, rfl, hadm⟩ := reachable ha hl hs
  obtain ⟨t, rfl, ho, hv⟩ := result_control hadm hc
  exact ⟨t, ho, hv, rfl⟩
end Silmaril.Wasm.V1.SOS.ImportFamilyNativeFinite.Proofs
