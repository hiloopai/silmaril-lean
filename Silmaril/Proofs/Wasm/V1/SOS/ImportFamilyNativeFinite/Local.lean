module
public import Silmaril.Wasm.V1.SOS.ImportFamilyNativeFinite.Defs
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamilyNativeFinite.Proofs
open ImportFamily Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime
open V1.Execution

theorem pending_callout {k : Nat} (hk : Bound k) (i : Fin k) (remaining : List (Fin k))
    (p : Values) (s : NativeStore k) (hf : s.funcs[i.val]? = some (.host ⟨[], []⟩ i)) :
    CalloutAt (parked hk i remaining p s) (callout hk i remaining p) :=
  ⟨by simp [parked, nativeWrap, callout, Callout.fill, Callout.redex, EvalCtx.plug, coding, values], hf, rfl⟩

/-- Exhaustive actual native-step alternatives; D remains an actual self-step. -/
theorem parked_step_iff {k : Nat} (host : NativeHost k) (hk : Bound k) (i : Fin k)
    (remaining : List (Fin k)) (p : Values) (s : NativeStore k)
    (hf : s.funcs[i.val]? = some (.host ⟨[], []⟩ i)) (d : V1.Execution.Config (Fin k)) :
    Step host (parked hk i remaining p s) d ↔
      (∃ t q, host i s [] (.returned t (.values q)) ∧ d = nativeBody hk remaining (p ++ q) t) ∨
      (∃ t, host i s [] (.returned t .trap) ∧ d = trapped p (nativeCalls hk remaining) t) ∨
      (host i s [] .diverged ∧ d = parked hk i remaining p s) := by
  rw [(pending_callout hk i remaining p s hf).step_iff, Answer.iff]
  constructor
  · rintro (⟨t, r, hr, rfl⟩ | ⟨hd, rfl⟩)
    · cases r with
      | values q => exact .inl ⟨t, q, hr, by simp [resume, callout, Callout.fill, EvalCtx.plug, nativeBody, nativeWrap, parked, values, result, List.map_append, List.append_assoc, coding]⟩
      | trap => exact .inr (.inl ⟨t, hr, by simp [resume, callout, Callout.fill, EvalCtx.plug, trapped, nativeWrap, parked, values, result, coding]⟩)
    · exact .inr (.inr ⟨hd, rfl⟩)
  · rintro (⟨t, q, hr, rfl⟩ | ⟨t, hr, rfl⟩ | ⟨hd, rfl⟩)
    · exact .inl ⟨t, .values q, hr, by simp [resume, callout, Callout.fill, EvalCtx.plug, nativeBody, nativeWrap, parked, values, result, List.map_append, List.append_assoc, coding]⟩
    · exact .inl ⟨t, .trap, hr, by simp [resume, callout, Callout.fill, EvalCtx.plug, trapped, nativeWrap, parked, values, result, coding]⟩
    · exact .inr ⟨hd, rfl⟩

theorem parked_next {k : Nat} {host : NativeHost k} {R : Policy k} {hk : Bound k}
    {schedule : List (Fin k)} (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule)
    {i : Fin k} {remaining : List (Fin k)} {p : Values} {s : NativeStore k}
    (hh : History R hk schedule (i :: remaining) p s) {d : V1.Execution.Config (Fin k)}
    (hs : Step host (parked hk i remaining p s) d) :
    ∃ c : Control k, d = config hk schedule c ∧ Admitted R hk schedule c := by
  rcases (parked_step_iff host hk i remaining p s (hl _ _ _ _ hh) d).mp hs with
    ⟨t, q, hr, rfl⟩ | ⟨t, hr, rfl⟩ | ⟨_, rfl⟩
  · exact ⟨.body remaining (p ++ q) t, rfl, .values hh ((ha _ _ _ _ hh _ _).mp hr)⟩
  · exact ⟨.trapped p (nativeCalls hk remaining) t, rfl, .trap hh ((ha _ _ _ _ hh _ _).mp hr)⟩
  · exact ⟨.parked i remaining p s, rfl, hh⟩
end Silmaril.Wasm.V1.SOS.ImportFamilyNativeFinite.Proofs
