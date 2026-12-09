module
public import Silmaril.Wasm.V1.SOS.ImportFamilyNativeFinite.Defs
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeFinite.Classification
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeFinite.Calls
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamilyNativeFinite.Proofs
open ImportFamily Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime V1.Execution

theorem history_native_iff {k : Nat} {host : NativeHost k} {R : Policy k} {hk : Bound k} {schedule : List (Fin k)}
    (ha : Adequate host R hk schedule) {remaining : List (Fin k)} {p : Values} {s : NativeStore k} :
    NativeHistory host hk schedule remaining p s ↔ History R hk schedule remaining p s := by
  constructor
  · intro h
    induction h with
    | initial => exact .initial
    | values prior hr ih => exact .values ih ((ha _ _ _ _ ih _ _).mp hr)
  · intro h
    induction h with
    | initial => exact .initial
    | values prior hr ih => exact .values ih ((ha _ _ _ _ prior _ _).mpr hr)

theorem native_lookup {k : Nat} {host : NativeHost k} {R : Policy k} {hk : Bound k} {schedule : List (Fin k)}
    (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule) : NativeLookup host hk schedule := by
  intro i remaining p s hh
  exact hl _ _ _ _ ((history_native_iff ha).mp hh)

theorem policy_history_reached {k : Nat} {host : NativeHost k} {R : Policy k} {hk : Bound k} {schedule remaining : List (Fin k)}
    (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule) {p : Values} {s : NativeStore k}
    (hh : History R hk schedule remaining p s) :
    Steps host (NoStart.initial (prepared hk schedule)) (nativeBody hk remaining p s) :=
  native_history_reached (native_lookup ha hl) ((history_native_iff ha).mpr hh)

theorem pending_prefix {k : Nat} {host : NativeHost k} {R : Policy k} {hk : Bound k} {schedule : List (Fin k)}
    (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule) {i : Fin k} {remaining : List (Fin k)} {p : Values} {s : NativeStore k}
    (hh : History R hk schedule (i :: remaining) p s) :
    Steps host (NoStart.initial (prepared hk schedule)) (parked hk i remaining p s) :=
  (policy_history_reached ha hl hh).tail (body_call_step host hk i remaining p s)

theorem outcome_native_iff {k : Nat} {host : NativeHost k} {R : Policy k} {hk : Bound k} {schedule : List (Fin k)}
    (ha : Adequate host R hk schedule) {t : NativeStore k} {r : NativeResult} :
    Outcome (nativeReplies host) schedule (prepared hk schedule).store t r ↔ ResultPolicy R hk schedule t r := by
  constructor
  · intro ho
    cases ho with
    | values hh => exact .values ((history_native_iff ha).mp hh)
    | trap hh hr =>
      have hp := (history_native_iff ha).mp hh
      exact .trap hp ((ha _ _ _ _ hp _ _).mp hr)
  · intro ho
    cases ho with
    | values hh => exact .values ((history_native_iff ha).mpr hh)
    | trap hh hr => exact .trap ((history_native_iff ha).mpr hh) ((ha _ _ _ _ hh _ _).mpr hr)

theorem outcome_steps {k : Nat} {host : NativeHost k} {R : Policy k} {hk : Bound k} {schedule : List (Fin k)}
    (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule) {t : NativeStore k} {r : NativeResult}
    (ho : ResultPolicy R hk schedule t r) (hv : CallerStart.VoidResult r) :
    Steps host (NoStart.initial (prepared hk schedule)) (nativeDone t r) := by
  have hf := native_outcome_frame (native_lookup ha hl) ((outcome_native_iff ha).mpr ho)
  refine hf.tail ?_
  cases r with
  | trap => exact .pure t (nativeFrame k) (.frameTrap 0 (nativeFrame k))
  | values p =>
    cases p with
    | nil => exact .pure t (nativeFrame k) (.frameDone 0 (nativeFrame k) [] rfl)
    | cons v p => simp [CallerStart.VoidResult] at hv

/-- Both directions preserve the whole actual native endpoint, not an erased store or existence-only result. -/
theorem finishes_iff {k : Nat} {host : NativeHost k} {R : Policy k} {hk : Bound k} {schedule : List (Fin k)}
    (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule) {d : V1.Execution.Config (Fin k)} {r : NativeResult} :
    (Steps host (NoStart.initial (prepared hk schedule)) d ∧ d.code = result r) ↔
      ∃ t, ResultPolicy R hk schedule t r ∧ CallerStart.VoidResult r ∧ d = nativeDone t r := by
  constructor
  · rintro ⟨hs, hc⟩
    exact finishes_only ha hl hs hc
  · rintro ⟨t, ho, hv, rfl⟩
    exact ⟨outcome_steps ha hl ho hv, rfl⟩

theorem result_store_iff {k : Nat} {host : NativeHost k} {R : Policy k} {hk : Bound k} {schedule : List (Fin k)}
    (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule) {t : NativeStore k} {r : NativeResult} :
    Steps host (NoStart.initial (prepared hk schedule)) (nativeDone t r) ↔
      ResultPolicy R hk schedule t r ∧ CallerStart.VoidResult r := by
  constructor
  · intro hs
    obtain ⟨s, ho, hv, he⟩ := finishes_only ha hl hs rfl
    have hst : t = s := congrArg (fun c : V1.Execution.Config (Fin k) => c.store) he
    subst s
    exact ⟨ho, hv⟩
  · rintro ⟨ho, hv⟩
    exact outcome_steps ha hl ho hv

theorem instantiation_iff {k : Nat} {host : NativeHost k} {R : Policy k} {hk : Bound k} {schedule : List (Fin k)}
    (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule) {t : NativeStore k} {m : ModuleInst} {r : NativeResult} :
    Instantiation host (input k) (sourceModule hk schedule) (supplied k) t m r ↔
      m = moduleInstance k ∧ ResultPolicy R hk schedule t r ∧ CallerStart.VoidResult r := by
  constructor
  · intro h
    obtain ⟨p, hp, hm, ht⟩ := h.prepared
    rw [prepare_exact hk schedule] at hp
    cases hp
    subst m
    exact ⟨rfl, (result_store_iff ha hl).mp ht⟩
  · rintro ⟨rfl, ho, hv⟩
    exact native_instantiation_of_outcome (native_lookup ha hl) ((outcome_native_iff ha).mpr ho) hv
end Silmaril.Wasm.V1.SOS.ImportFamilyNativeFinite.Proofs
