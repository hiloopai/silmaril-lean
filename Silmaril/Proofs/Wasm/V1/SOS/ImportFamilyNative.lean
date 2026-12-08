module
public import Silmaril.Wasm.V1.SOS.ImportFamily.Defs
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyAdmission
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyHistory
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamily.Proofs
open Silmaril.Wasm.Execution.Runtime Silmaril.Wasm.V1.Execution
variable {k : Nat} {host : NativeHost k}

theorem prepared_lookup (hk : Bound k) (schedule : List (Fin k)) (i : Fin k) :
    (prepared hk schedule).store.funcs[i.val]? = some (.host ⟨[], []⟩ i) := by
  change ((input k).funcs ++ _)[i.val]? = _
  rw [List.getElem?_append_left (by simpa only [input_length] using i.isLt)]
  exact input_lookup i

theorem native_start_lookup (hk : Bound k) (schedule : List (Fin k)) :
    (prepared hk schedule).store.funcs[k]? = some (.wasm ⟨[], []⟩ (moduleInstance k) (function hk schedule)) := by
  change ((input k).funcs ++ _)[k]? = _
  simp [input]

theorem native_lookup_of_after {hk : Bound k} {schedule : List (Fin k)}
    (h : NativeLookupAfter host hk schedule) : NativeLookup host hk schedule := by
  intro i remaining p s hp
  cases hp with
  | initial => exact prepared_lookup hk _ i
  | values prior hr => exact h _ _ _ _ _ _ _ prior hr

theorem native_continuation_values (hk : Bound k) (i : Fin k) (s t : NativeStore k) (p q : Values) (tail : List Admin)
    (hf : s.funcs[i.val]? = some (.host ⟨[], []⟩ i)) (hh : host i s [] (.returned t (.values q))) :
    Steps host (nativeWrap s (values p ++ .source (.call (index hk i)) :: tail))
      (nativeWrap t (values (p++q) ++ tail)) :=
  CallNative.generic_continuation_values s t (nativeFrame k) p q tail (index hk i) (address i) i (module_lookup hk i) hf hh

theorem native_continuation_trap (hk : Bound k) (i : Fin k) (s t : NativeStore k) (p : Values) (tail : List Admin)
    (hf : s.funcs[i.val]? = some (.host ⟨[], []⟩ i)) (hh : host i s [] (.returned t .trap)) :
    Steps host (nativeWrap s (values p ++ .source (.call (index hk i)) :: tail)) (nativeWrap t [.trap]) :=
  CallNative.generic_continuation_trap s t (nativeFrame k) p tail (index hk i) (address i) i (module_lookup hk i) hf hh

theorem native_segment_continuation (hk : Bound k) {a b : List (Fin k)} {p q : Values} {s t : NativeStore k}
    (h : Segment (nativeReplies host) a p s b q t)
    (hl : ∀ i remaining v u, Segment (nativeReplies host) a p s (i :: remaining) v u →
      u.funcs[i.val]? = some (.host ⟨[], []⟩ i)) :
    Steps host (nativeBody hk a p s) (nativeBody hk b q t) := by
  induction h with
  | initial => exact .refl
  | @values i rest p q s t prior hr ih =>
    have hc := native_continuation_values hk i s t p q (nativeCalls hk rest) (hl _ _ _ _ prior) hr
    exact ih.trans (by simpa only [nativeBody, nativeCalls, List.map_cons] using hc)

theorem native_initial_body (hk : Bound k) (schedule : List (Fin k)) (host : NativeHost k) :
    Step host (NoStart.initial (prepared hk schedule)) (nativeBody hk schedule [] (prepared hk schedule).store) := by
  simpa [NoStart.initial, prepared, function, nativeBody, nativeCalls, nativeWrap, nativeFrame,
    values, expression, List.map_map, Function.comp_def] using
    (Step.invokeWasm (host := host) (prepared hk schedule).store (nativeFrame k) ⟨k⟩ ⟨[], []⟩
      (moduleInstance k) (function hk schedule) [] (native_start_lookup hk schedule) rfl (by decide))

theorem native_history_reached {hk : Bound k} {schedule remaining : List (Fin k)} {p : Values} {s : NativeStore k}
    (hl : NativeLookup host hk schedule) (hp : NativeHistory host hk schedule remaining p s) :
    Steps host (NoStart.initial (prepared hk schedule)) (nativeBody hk remaining p s) :=
  (Relation.ReflTransGen.single (native_initial_body hk schedule host)).trans (native_segment_continuation hk hp hl)

theorem native_outcome_frame {hk : Bound k} {schedule : List (Fin k)} {t : NativeStore k} {r : NativeResult}
    (hl : NativeLookup host hk schedule) (hr : Outcome (nativeReplies host) schedule (prepared hk schedule).store t r) :
    Steps host (NoStart.initial (prepared hk schedule)) (nativeResultFrame t r) := by
  cases hr with
  | @values p t hp =>
    apply (native_history_reached hl hp).trans
    apply Relation.ReflTransGen.single
    simpa only [nativeBody, nativeCalls, List.map_nil, List.append_nil, nativeWrap, nativeResultFrame, result] using
      (Step.frame (Step.pure (host := host) t (nativeFrame k) (.labelDone 0 [] p)) 0 (nativeFrame k))
  | @trap i remaining p s t hp hh =>
    have hc : Steps host (nativeBody hk (i :: remaining) p s) (nativeWrap t [.trap]) := by
      simpa only [nativeBody, nativeCalls, List.map_cons] using
        native_continuation_trap hk i s t p (nativeCalls hk remaining) (hl _ _ _ _ hp) hh
    exact (native_history_reached hl hp).trans (hc.trans
      (Relation.ReflTransGen.single (.frame (.pure _ _ (.labelTrap 0 [])) 0 (nativeFrame k))))

theorem native_instantiation_of_outcome {hk : Bound k} {schedule : List (Fin k)} {t : NativeStore k} {r : NativeResult}
    (hl : NativeLookup host hk schedule) (hr : Outcome (nativeReplies host) schedule (prepared hk schedule).store t r)
    (hv : CallerStart.VoidResult r) :
    Instantiation host (input k) (sourceModule hk schedule) (supplied k) t (moduleInstance k) r := by
  have hc : Step host (nativeResultFrame t r) (nativeDone t r) := by
    cases r with
    | trap => exact .pure _ _ (.frameTrap 0 (nativeFrame k))
    | values p =>
      change p = [] at hv
      subst p
      exact .pure _ _ (.frameDone 0 (nativeFrame k) [] rfl)
  exact ⟨valid hk schedule, imports hk schedule, prepared hk schedule, prepare_exact hk schedule, rfl,
    (native_outcome_frame hl hr).trans (Relation.ReflTransGen.single hc)⟩
end Silmaril.Wasm.V1.SOS.ImportFamily.Proofs
