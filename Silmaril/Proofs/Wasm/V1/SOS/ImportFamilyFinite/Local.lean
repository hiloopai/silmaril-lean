module
public import Silmaril.Wasm.V1.SOS.ImportFamilyFinite.Defs
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamilyFinite.Proofs
open Silmaril.Wasm.Execution.Core
open ImportFamily
variable {k : Nat} {host : HostSemantics (Fin k)} {R : CoreReplies k} {hk : Bound k} {schedule : List (Fin k)}

theorem start_lookup (hk : Bound k) : (frame k).module.funcs[(startIndex hk).toNat]? = some k := by
  simp [frame, moduleInstance, Silmaril.Wasm.Execution.Runtime.ModuleInst.toCore, List.map_append, List.map_ofFn, start_roundtrip]

theorem start_inv {d : Config (Fin k)} (h : Step .spec host (entry hk schedule) d) : d = invocation hk schedule :=
  h.call_inv_of (a := k) (fi := Silmaril.Wasm.Execution.Runtime.FuncInst.toCore
    (.wasm ⟨[], []⟩ (moduleInstance k) (function hk schedule).toLime)) (start_lookup hk) (store_start_lookup hk schedule)

theorem invoke_inv {d : Config (Fin k)} (h : Step .spec host (invocation hk schedule) d) :
    d = body hk schedule [] (store hk schedule) := by
  have hh := h.callRef_wasm_inv_exact (vs := []) (a := k)
    (fi := Silmaril.Wasm.Execution.Runtime.FuncInst.toCore
      (.wasm ⟨[], []⟩ (moduleInstance k) (function hk schedule).toLime))
    (code := (function hk schedule).toLime.toCore) (by trivial) (store_start_lookup hk schedule) rfl
    (Validation.Expand.iff.mpr (V1.FuncType.toDefType_expand ⟨[], []⟩)) rfl
  convert hh using 1;
    simp [function_code, body, calls, expression, List.map_map, Function.comp_def,
      CallSchedule.coreValues, CallSequence.coreValues, SequentialRaw.coreValues, vals, wrap,
      Silmaril.Wasm.Execution.Runtime.FuncInst.toCore, Frame.forCall, frame, Validation.Ty.length]

theorem body_call_inv (i : Fin k) (remaining : List (Fin k)) (p : Values) (s : Store (Fin k))
    (hf : s.funcs[i.val]? = some (hostFunction i)) {d : Config (Fin k)}
    (h : Step .spec host (body hk (i :: remaining) p s) d) : d = parked hk i remaining p s :=
  SequentialRaw.generic_call_inv s (frame k) (CallSchedule.coreValues p) (calls hk remaining)
    (index hk i) i.val i (core_module_lookup hk i) hf h

theorem parked_step_iff (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule)
    (i : Fin k) (remaining : List (Fin k)) (p : Values) (s : Store (Fin k))
    (hp : History R hk schedule (i :: remaining) p s) (d : Config (Fin k)) :
    Step .spec host (parked hk i remaining p s) d ↔
      (∃ q t, R i s (.values q) t ∧ d = body hk remaining (p ++ q) t) ∨
      (∃ t, R i s .trap t ∧ d = trapped (CallSchedule.coreValues p) (calls hk remaining) t) ∨
      (host i s [] .diverged ∧ d = parked hk i remaining p s) := by
  constructor
  · intro h
    rcases SequentialRaw.generic_host_inv s (frame k) (CallSchedule.coreValues p) (calls hk remaining) i.val i (hl _ _ _ _ hp) h with
      ⟨t, r, hh, hd⟩ | ⟨hh, hd⟩
    · obtain ⟨q, hq, rfl⟩ := (ha _ _ _ _ hp _ _).mp hh
      cases q with
      | values q => exact .inl ⟨q, t, hq, by simpa [body, wrap, CallSchedule.coreValues, CallSequence.coreValues, SequentialRaw.coreValues,
          Silmaril.Wasm.Execution.Runtime.Result.toCore, Result.toAdmin, vals, List.map_append, List.append_assoc] using hd⟩
      | trap => exact .inr (.inl ⟨t, hq, hd⟩)
    · exact .inr (.inr ⟨hh, hd⟩)
  · rintro (⟨q, t, hq, rfl⟩ | ⟨t, hq, rfl⟩ | ⟨hh, rfl⟩)
    · have he := SequentialRaw.generic_host_return s t (frame k) (CallSchedule.coreValues p) (calls hk remaining) i.val i
        (.values (CallSchedule.coreValues q)) (hl _ _ _ _ hp) ((ha _ _ _ _ hp _ _).mpr ⟨.values q, hq, rfl⟩)
      simpa [parked, body, wrap, CallSchedule.coreValues, CallSequence.coreValues, SequentialRaw.coreValues, Result.toAdmin, vals,
        List.map_append, List.append_assoc] using he
    · exact SequentialRaw.generic_host_return s t (frame k) (CallSchedule.coreValues p) (calls hk remaining) i.val i .trap
        (hl _ _ _ _ hp) ((ha _ _ _ _ hp _ _).mpr ⟨.trap, hq, rfl⟩)
    · exact SequentialRaw.generic_host_div s (frame k) (CallSchedule.coreValues p) (calls hk remaining) i.val i (hl _ _ _ _ hp) hh

theorem body_nil_inv (p : Values) (s : Store (Fin k)) {d : Config (Fin k)}
    (h : Step .spec host (body hk [] p s) d) : d = resultFrame s (.values p) := by
  have hh : Step .spec host (wrap s (vals (CallSchedule.coreValues p))) d := by simpa [body, calls] using h
  obtain ⟨s', f', code, hs, hd⟩ := Termination.frame_label_inv hh
  rcases hs.label_inv with ⟨_, _, _, hi, _⟩ | ⟨out, hx, he⟩
  · exact False.elim (Step.result_stuck (.values (CallSchedule.coreValues p)) hi)
  · have hout := CallerTransport.label_result_exit (r := .values p) hx
    rw [hout] at he
    cases he
    exact hd

theorem frame_step_iff (s : Store (Fin k)) (r : NativeResult) (d : Config (Fin k)) :
    Step .spec host (resultFrame s r) d ↔ CallerStart.VoidResult r ∧ d = done s r := by
  constructor
  · intro h
    rcases h.frame_inv with ⟨_, _, _, hi, _⟩ | ⟨out, hx, hd⟩
    · exact False.elim (Step.result_stuck r.toCore hi)
    · obtain ⟨he, hv⟩ := CallerTransport.frame_result_exit_generic hx
      rw [he] at hd
      exact ⟨hv, hd⟩
  · rintro ⟨hv, rfl⟩
    cases r with
    | trap => exact .trapFrame
    | values vs => have hz : vs = [] := hv; subst vs; exact .frameVals (vs := []) rfl

/-- Every actual partial cleanup step strictly reduces residue or exits LABEL. -/
theorem trapped_descent (w : List Val) (tail : List Admin) (s : Store (Fin k)) {d : Config (Fin k)}
    (h : Step .spec host (trapped w tail s) d) :
    (∃ u rest, u.length + rest.length < w.length + tail.length ∧ d = trapped u rest s) ∨ d = resultFrame s .trap := by
  obtain ⟨s', f', code, hi, hd⟩ := Termination.frame_label_inv h
  rcases hi.label_inv with ⟨_, _, _, hs, he⟩ | ⟨out, hx, he⟩
  · obtain ⟨u, rest, hn, hu⟩ := CallSchedule.trap_code_descent_generic w tail hs
    cases hu
    cases he
    exact .inl ⟨u, rest, hn, hd⟩
  · rw [CallSchedule.trap_exit w tail hx] at he
    cases he
    exact .inr hd
end Silmaril.Wasm.V1.SOS.ImportFamilyFinite.Proofs
