module
public import Silmaril.Wasm.V1.SOS.ImportFamilyNativeTraces.Defs
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeTraces.Divergence
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamilyNativeTraces.Proofs
open ImportFamily ImportFamilyNativeFinite Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime V1.Execution

theorem model_returned_adequate {k : Nat} (reply : Fin k → Nat → NativeResult) (D : Fin k → Nat → Prop)
    (hk : Bound k) (schedule : List (Fin k)) :
    Adequate (nativeDHost reply D) (nativeReplies (runtimeHost reply)) hk schedule := by
  intro i remaining p s hh t r
  simp [nativeDHost, nativeReplies]

theorem model_D_adequate {k : Nat} (reply : Fin k → Nat → NativeResult) (D : Fin k → Nat → Prop)
    (hk : Bound k) (schedule : List (Fin k)) :
    DivergenceAdequate (nativeDHost reply D) (nativeReplies (runtimeHost reply)) (fun i s => D i s.globals.length) hk schedule := by
  intro i remaining p s hh
  simp [nativeDHost, runtimeHost]

theorem model_divergence_iff {k : Nat} (reply : Fin k → Nat → NativeResult) (D : Fin k → Nat → Prop)
    (hk : Bound k) (schedule : List (Fin k)) :
    Diverges (nativeDHost reply D) (NoStart.initial (prepared hk schedule)) ↔
      ∃ i remaining p s, History (nativeReplies (runtimeHost reply)) hk schedule (i :: remaining) p s ∧ D i s.globals.length :=
  policy_divergence_iff (model_returned_adequate reply D hk schedule) (runtime_lookup reply hk schedule) (model_D_adequate reply D hk schedule)

theorem model_history_count {k : Nat} (reply : Fin k → Nat → NativeResult) {hk : Bound k}
    {schedule remaining : List (Fin k)} {p : Values} {s : NativeStore k}
    (hh : History (nativeReplies (runtimeHost reply)) hk schedule remaining p s) :
    s.globals.length + remaining.length = schedule.length := by
  induction hh with
  | initial => change 0 + schedule.length = schedule.length; omega
  | @values i remaining p q s t prior hr ih =>
    have ht : t = nativeBump i s := (Host.Outcome.returned.inj hr.2).1
    subst t
    simp only [nativeBump, List.length_append, List.length_cons, List.length_nil] at ih ⊢
    omega

theorem model_history_drop {k : Nat} (reply : Fin k → Nat → NativeResult) {hk : Bound k}
    {schedule remaining : List (Fin k)} {p : Values} {s : NativeStore k}
    (hh : History (nativeReplies (runtimeHost reply)) hk schedule remaining p s) :
    remaining = schedule.drop s.globals.length := by
  induction hh with
  | initial => rfl
  | @values i remaining p q s t prior hr ih =>
    have ht : t = nativeBump i s := (Host.Outcome.returned.inj hr.2).1
    subst t
    have he := congrArg (List.drop 1) ih
    simpa [nativeBump, List.drop_drop, Nat.add_comm] using he
end Silmaril.Wasm.V1.SOS.ImportFamilyNativeTraces.Proofs
