module
public import Silmaril.Wasm.V1.SOS.ImportFamilyNativeFinite.Defs
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeFinite.Exact
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamilyNativeFinite.Proofs
open ImportFamily Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime V1.Execution

theorem lookup_of_after {k : Nat} {R : Policy k} {hk : Bound k} {schedule : List (Fin k)}
    (hl : LookupAfter R hk schedule) : Lookup R hk schedule := by
  intro i remaining p s hh
  cases hh with
  | initial => exact prepared_lookup hk _ i
  | values prior hr => exact hl _ _ _ _ _ _ _ prior hr

theorem instantiation_iff_of_after {k : Nat} {host : NativeHost k} {R : Policy k} {hk : Bound k} {schedule : List (Fin k)}
    (ha : Adequate host R hk schedule) (hl : LookupAfter R hk schedule) {t : NativeStore k} {m : ModuleInst} {r : NativeResult} :
    Instantiation host (input k) (sourceModule hk schedule) (supplied k) t m r ↔
      m = moduleInstance k ∧ ResultPolicy R hk schedule t r ∧ CallerStart.VoidResult r :=
  instantiation_iff ha (lookup_of_after hl)

theorem actual_adequate {k : Nat} (host : NativeHost k) (hk : Bound k) (schedule : List (Fin k)) :
    Adequate host (nativeReplies host) hk schedule := by
  intro i remaining p s hh t r
  rfl

theorem actual_instantiation_iff {k : Nat} {host : NativeHost k} {hk : Bound k} {schedule : List (Fin k)}
    (hl : NativeLookup host hk schedule) {t : NativeStore k} {m : ModuleInst} {r : NativeResult} :
    Instantiation host (input k) (sourceModule hk schedule) (supplied k) t m r ↔
      m = moduleInstance k ∧ Outcome (nativeReplies host) schedule (prepared hk schedule).store t r ∧ CallerStart.VoidResult r :=
  instantiation_iff (actual_adequate host hk schedule) hl

theorem runtime_instantiation_iff {k : Nat} (reply : Fin k → Nat → NativeResult) (hk : Bound k) (schedule : List (Fin k))
    {t : NativeStore k} {m : ModuleInst} {r : NativeResult} :
    Instantiation (runtimeHost reply) (input k) (sourceModule hk schedule) (supplied k) t m r ↔
      m = moduleInstance k ∧ Outcome (nativeReplies (runtimeHost reply)) schedule (prepared hk schedule).store t r ∧ CallerStart.VoidResult r :=
  actual_instantiation_iff (runtime_lookup reply hk schedule)

theorem withD_adequate {k : Nat} (host : NativeHost k) (hk : Bound k) (schedule : List (Fin k)) :
    Adequate (withD host) (nativeReplies host) hk schedule := by
  intro i remaining p s hh t r
  simp [withD, nativeReplies]

/-- Exact finite native endpoints are unaffected by adding D self-steps; no global observer/no-D claim. -/
theorem withD_instantiation_iff {k : Nat} {host : NativeHost k} {hk : Bound k} {schedule : List (Fin k)}
    (hl : NativeLookup host hk schedule) {t : NativeStore k} {m : ModuleInst} {r : NativeResult} :
    Instantiation (withD host) (input k) (sourceModule hk schedule) (supplied k) t m r ↔
      Instantiation host (input k) (sourceModule hk schedule) (supplied k) t m r := by
  rw [instantiation_iff (withD_adequate host hk schedule) hl, actual_instantiation_iff hl]

theorem word_history_length {k : Nat} {hk : Bound k} {schedule remaining : List (Fin k)} {p : Values} {s : NativeStore k}
    (hh : NativeHistory (runtimeHost wordReply) hk schedule remaining p s) :
    p.length + remaining.length = schedule.length := by
  induction hh with
  | initial => simp
  | @values i remaining p q s t prior hr ih =>
    simp [nativeReplies, runtimeHost, wordReply] at hr
    obtain ⟨_, rfl⟩ := hr
    simp only [List.length_append, List.length_cons, List.length_nil] at *
    omega

/-- Universal supported finite exclusion from native arbitrary-Step necessity, not a raw stuck witness. -/
theorem word_no_instantiation {k : Nat} {hk : Bound k} {schedule : List (Fin k)} (hne : schedule ≠ [])
    {t : NativeStore k} {m : ModuleInst} {r : NativeResult} :
    ¬ Instantiation (runtimeHost wordReply) (input k) (sourceModule hk schedule) (supplied k) t m r := by
  intro h
  obtain ⟨_, ho, hv⟩ := (runtime_instantiation_iff wordReply hk schedule).mp h
  cases ho with
  | values hh =>
    have hc := word_history_length hh
    simp only [CallerStart.VoidResult] at hv
    subst hv
    have he : schedule = [] := by cases schedule <;> simp_all
    exact hne he
  | trap hh hr => simp [nativeReplies, runtimeHost, wordReply] at hr
end Silmaril.Wasm.V1.SOS.ImportFamilyNativeFinite.Proofs
