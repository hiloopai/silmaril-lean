module
public import Silmaril.Wasm.V1.SOS.ImportFamilyNativeFinite.Defs
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamilyNativeFinite.Proofs
open ImportFamily Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime V1.Execution

theorem result_no_step {H : Type} {host : HostSemantics H} {s : Store H} {f : Frame}
    {r : NativeResult} {d : V1.Execution.Config H} : ¬ Step host ⟨s, f, result r⟩ d := by
  cases r with
  | trap => exact FrameTrap.trap_no_step
  | values vs => intro h; exact h.firstRedex_ne_none (firstRedex_values vs)

theorem entry_successor {k : Nat} {host : NativeHost k} {hk : Bound k} {schedule : List (Fin k)}
    {d : V1.Execution.Config (Fin k)} (h : Step host (NoStart.initial (prepared hk schedule)) d) :
    d = nativeBody hk schedule [] (prepared hk schedule).store := by
  have he := StartInversion.invoke_successor h (a := ⟨k⟩) rfl (native_start_lookup hk schedule)
  simpa [NoStart.initial, prepared, function, nativeBody, nativeCalls, nativeWrap, nativeFrame,
    values, expression, List.map_map, Function.comp_def] using he

theorem body_nil_successor {k : Nat} {host : NativeHost k} {hk : Bound k} {p : Values}
    {s : NativeStore k} {d : V1.Execution.Config (Fin k)} (h : Step host (nativeBody hk [] p s) d) :
    d = nativeResultFrame s (.values p) := by
  obtain ⟨hf, hi | ⟨after, hp, _, _⟩⟩ := h.frame_inv (p := []) (q := []) rfl
  · obtain ⟨fr, code, hi, hc⟩ := hi
    rcases hi.label_inv (p := []) (q := []) rfl with ⟨body, hb, _⟩ | ⟨after, hp, hs, hfr, hcode⟩
    · simp only [nativeCalls, List.map_nil, List.append_nil] at hb
      exact (result_no_step (r := .values p) hb).elim
    · simp only [nativeCalls, List.map_nil, List.append_nil] at hp
      have he := CallerStart.pure_label_result (r := .values p) hp
      cases d
      simp_all [nativeBody, nativeWrap, nativeResultFrame, values, result]
  · exact (CallerStart.pure_frame_label hp).elim

theorem frame_successor {k : Nat} {host : NativeHost k} {s : NativeStore k} {r : NativeResult}
    {d : V1.Execution.Config (Fin k)} (h : Step host (nativeResultFrame s r) d) :
    CallerStart.VoidResult r ∧ d = nativeDone s r := by
  obtain ⟨hf, hi | ⟨after, hp, hs, hc⟩⟩ := h.frame_inv (p := []) (q := []) rfl
  · obtain ⟨_, _, hb, _⟩ := hi
    exact (result_no_step hb).elim
  · obtain ⟨hr, he⟩ := CallerStart.pure_frame_result hp
    refine ⟨?_, ?_⟩
    · rcases hr with rfl | ⟨vs, rfl, hv⟩
      · trivial
      · simpa [CallerStart.VoidResult] using hv
    · cases d
      simp_all [nativeResultFrame, nativeDone, values]
end Silmaril.Wasm.V1.SOS.ImportFamilyNativeFinite.Proofs
