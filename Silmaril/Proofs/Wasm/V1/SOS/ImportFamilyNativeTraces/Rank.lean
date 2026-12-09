module
public import Silmaril.Wasm.V1.SOS.ImportFamilyNativeTraces.Defs
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamilyNativeTraces.Proofs
open ImportFamily ImportFamilyNativeFinite Silmaril.Wasm.Execution.Runtime V1.Execution

theorem sourceCalls_values (p : Values) (tail : List Admin) : sourceCalls (values p ++ tail) = sourceCalls tail := by
  induction p with
  | nil => rfl
  | cons v p ih =>
    rcases v with ⟨t, b⟩
    cases t <;> simpa [values, value, sourceCalls] using ih

theorem sourceCalls_calls {k : Nat} (hk : Bound k) (remaining : List (Fin k)) :
    sourceCalls (nativeCalls hk remaining) = remaining.length := by
  induction remaining with
  | nil => rfl
  | cons i remaining ih => simpa [nativeCalls, sourceCalls] using ih

theorem rank_body {k : Nat} (hk : Bound k) (schedule remaining : List (Fin k)) (p : Values) (s : NativeStore k) :
    rank schedule (nativeBody hk remaining p s) = (2 * remaining.length + 2, 0) := by
  cases remaining with
  | nil => simp [rank, nativeBody, nativeWrap, nativeCalls, codeRank]
  | cons i remaining =>
    have hhead : firstRedex (values p ++ nativeCalls hk (i :: remaining)) = some (.source (.call (index hk i))) := by
      simp [nativeCalls, firstRedex_cons, asValue?]
    simp only [rank, nativeBody, nativeWrap, codeRank, hhead, sourceCalls_values, sourceCalls_calls, List.length_cons]

theorem rank_parked {k : Nat} (hk : Bound k) (schedule : List (Fin k)) (i : Fin k) (remaining : List (Fin k))
    (p : Values) (s : NativeStore k) : rank schedule (parked hk i remaining p s) = (2 * remaining.length + 3, 0) := by
  simp [rank, parked, nativeWrap, codeRank, sourceCalls_values, sourceCalls, sourceCalls_calls]

theorem rank_trapped {k : Nat} (schedule : List (Fin k)) (p : Values) (tail : List Admin) (s : NativeStore k) :
    rank schedule (trapped p tail s) = (2, p.length + tail.length + 1) := by
  have hlen : (values p).length = p.length := List.length_map _
  simp [rank, trapped, nativeWrap, codeRank, firstRedex_cons, asValue?, hlen, Nat.add_comm, Nat.add_left_comm]

theorem rank_entry {k : Nat} (hk : Bound k) (schedule : List (Fin k)) :
    rank schedule (NoStart.initial (prepared hk schedule)) = (2 * schedule.length + 3, 0) := rfl

theorem rank_frame {k : Nat} (schedule : List (Fin k)) (s : NativeStore k) (r : NativeResult) :
    rank schedule (nativeResultFrame s r) = (1, 0) := by
  cases r with
  | trap => rfl
  | values p =>
    cases p with
    | nil => rfl
    | cons v p => rcases v with ⟨t, b⟩; cases t <;> rfl

theorem rank_done {k : Nat} (schedule : List (Fin k)) (s : NativeStore k) (r : NativeResult) :
    rank schedule (nativeDone s r) = (0, 0) := by
  cases r with
  | trap => rfl
  | values p =>
    cases p with
    | nil => rfl
    | cons v p => rcases v with ⟨t, b⟩; cases t <;> rfl

theorem rank_control {k : Nat} (hk : Bound k) (schedule : List (Fin k)) (c : Control k) :
    rank schedule (config hk schedule c) = controlRank schedule c := by
  cases c with
  | entry => exact rank_entry hk schedule
  | body remaining p s => exact rank_body hk schedule remaining p s
  | parked i remaining p s => exact rank_parked hk schedule i remaining p s
  | trapped p tail s => exact rank_trapped schedule p tail s
  | frame s r => exact rank_frame schedule s r
  | done s r => exact rank_done schedule s r
end Silmaril.Wasm.V1.SOS.ImportFamilyNativeTraces.Proofs
