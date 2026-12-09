module
public import Silmaril.Wasm.V1.SOS.ImportFamily.Defs
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyAdmission
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyCoreAdmission
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyHistory
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamily.Proofs
open Silmaril.Wasm.Execution.Core
variable {k : Nat} {host : HostSemantics (Fin k)}

theorem core_module_lookup (hk : Bound k) (i : Fin k) : (frame k).module.funcs[(index hk i).toNat]? = some i.val := by
  simp only [frame, moduleInstance, Silmaril.Wasm.Execution.Runtime.ModuleInst.toCore, List.map_append, List.map_ofFn,
    List.map_cons, List.map_nil, index_roundtrip]
  rw [List.getElem?_append_left (by simp)]
  simp [address, i.isLt]

theorem store_lookup (hk : Bound k) (schedule : List (Fin k)) (i : Fin k) :
    (store hk schedule).funcs[i.val]? = some (hostFunction i) := by
  simp only [store, prepared, input, Silmaril.Wasm.Execution.Runtime.Store.mapCode,
    Silmaril.Wasm.Execution.Runtime.Store.toCore, List.map_append, List.map_ofFn]
  rw [List.getElem?_append_left (by simp)]
  simp [hostFunction, i.isLt, Silmaril.Wasm.Execution.Runtime.FuncInst.mapCode]

theorem store_start_lookup (hk : Bound k) (schedule : List (Fin k)) :
    (store hk schedule).funcs[k]? = some (Silmaril.Wasm.Execution.Runtime.FuncInst.toCore
      (.wasm ⟨[], []⟩ (moduleInstance k) (function hk schedule).toLime)) := by
  simp [store, prepared, input, Silmaril.Wasm.Execution.Runtime.Store.mapCode,
    Silmaril.Wasm.Execution.Runtime.Store.toCore, Silmaril.Wasm.Execution.Runtime.FuncInst.mapCode, List.map_append, List.map_ofFn]

theorem translated_calls (hk : Bound k) (schedule : List (Fin k)) :
    V1.Expr.toCore (schedule.map (fun i => .call (index hk i))) = schedule.map (fun i => Wasm.Instr.call (index hk i)) := by
  induction schedule with
  | nil => rfl
  | cons i rest ih => exact congrArg (List.cons (Wasm.Instr.call (index hk i))) ih

theorem function_code (hk : Bound k) (schedule : List (Fin k)) :
    (function hk schedule).toCore = ⟨⟨0⟩, [], schedule.map (fun i => .call (index hk i))⟩ := by
  simp [function, V1.Func.toCore, translated_calls]

theorem start_step (hk : Bound k) (schedule : List (Fin k)) (host : HostSemantics (Fin k)) :
    Step .spec host (entry hk schedule) (invocation hk schedule) :=
  .call (a := k) (fi := Silmaril.Wasm.Execution.Runtime.FuncInst.toCore
    (.wasm ⟨[], []⟩ (moduleInstance k) (function hk schedule).toLime)) (by
      simp [frame, moduleInstance, Silmaril.Wasm.Execution.Runtime.ModuleInst.toCore,
        List.map_append, List.map_ofFn, start_roundtrip])
    (store_start_lookup hk schedule)

theorem invoke_step (hk : Bound k) (schedule : List (Fin k)) (host : HostSemantics (Fin k)) :
    Step .spec host (invocation hk schedule) (body hk schedule [] (store hk schedule)) := by
  have hh := Step.callRefFunc (host := host) (P := Numerics.Profile.spec) (vs := []) (ps := .nil) (rs := .nil)
    (s := store hk schedule) (f := frame k) (a := k) (c := .callRefType (V1.FuncType.toDefType ⟨[], []⟩))
    (fi := Silmaril.Wasm.Execution.Runtime.FuncInst.toCore
      (.wasm ⟨[], []⟩ (moduleInstance k) (function hk schedule).toLime))
    (code := (function hk schedule).toLime.toCore) (by trivial) (store_start_lookup hk schedule)
    (Validation.Expand.iff.mpr (V1.FuncType.toDefType_expand ⟨[], []⟩)) rfl rfl
  convert hh using 1 <;>
    simp [function_code, body, calls, expression, List.map_map, Function.comp_def,
      CallSchedule.coreValues, CallSequence.coreValues, SequentialRaw.coreValues, vals, wrap,
      Silmaril.Wasm.Execution.Runtime.FuncInst.toCore, Frame.forCall, frame, invocation, Validation.Ty.length]

theorem entry_prefix (hk : Bound k) (schedule : List (Fin k)) (host : HostSemantics (Fin k)) :
    Steps .spec host (entry hk schedule) (body hk schedule [] (store hk schedule)) :=
  Relation.ReflTransGen.head (start_step hk schedule host) (Relation.ReflTransGen.single (invoke_step hk schedule host))

theorem call_continuation_step (hk : Bound k) (i : Fin k) (s : Store (Fin k)) (p : List Val) (tail : List Admin)
    (hf : s.funcs[i.val]? = some (hostFunction i)) :
    Step .spec host (wrap s (vals p ++ .plain (.call (index hk i)) :: tail))
      (wrap s (vals p ++ ([.ref (.func i.val), .callRefType (V1.FuncType.toDefType ⟨[], []⟩)] ++ tail))) := by
  have hb : Step .spec host ⟨s, frame k, [.plain (.call (index hk i))]⟩
      ⟨s, frame k, [.ref (.func i.val), .callRefType (V1.FuncType.toDefType ⟨[], []⟩)]⟩ := .call (core_module_lookup hk i) hf
  exact .ctxtFrame (.ctxtLabel (Sim.Step.vals_left (Sim.Step.append_right hb tail) p))

theorem continuation_values (hk : Bound k) (i : Fin k) (s t : Store (Fin k)) (p q : Values) (tail : List Admin)
    (hf : s.funcs[i.val]? = some (hostFunction i))
    (hh : host i s [] (.returned t (.values (CallSchedule.coreValues q)))) :
    Steps .spec host (wrap s (vals (CallSchedule.coreValues p) ++ .plain (.call (index hk i)) :: tail))
      (wrap t (vals (CallSchedule.coreValues (p ++ q)) ++ tail)) := by
  refine Relation.ReflTransGen.head (call_continuation_step hk i s _ tail hf) ?_
  have he := SequentialRaw.generic_host_return s t (frame k) (CallSchedule.coreValues p) tail i.val i (.values (CallSchedule.coreValues q)) hf hh
  simpa [wrap, CallSchedule.coreValues, CallSequence.coreValues, SequentialRaw.coreValues, Result.toAdmin, vals, List.map_append, List.append_assoc] using
    Relation.ReflTransGen.single he

theorem lookup_of_after {R : CoreReplies k} {hk : Bound k} {schedule : List (Fin k)}
    (h : LookupAfter R hk schedule) : Lookup R hk schedule := by
  intro i remaining p s hp
  cases hp with
  | initial => exact store_lookup hk _ i
  | values prior hr => exact h _ _ _ _ _ _ _ prior hr

theorem segment_continuation {R : CoreReplies k} {hk : Bound k} {schedule a b : List (Fin k)} {p q : Values} {s t : Store (Fin k)}
    (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule) (history : History R hk schedule a p s)
    (segment : Segment R a p s b q t) : Steps .spec host (body hk a p s) (body hk b q t) := by
  induction segment with
  | initial => exact .refl
  | @values i rest p q s t prior hr ih =>
    have hp := segment_trans history prior
    have hc := continuation_values hk i s t p q (calls hk rest) (hl _ _ _ _ hp)
      ((ha _ _ _ _ hp _ _).mpr ⟨.values q, hr, rfl⟩)
    exact ih.trans (by simpa only [body, calls, List.map_cons] using hc)

theorem history_reached {R : CoreReplies k} {hk : Bound k} {schedule remaining : List (Fin k)} {p : Values} {s : Store (Fin k)}
    (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule) (hp : History R hk schedule remaining p s) :
    Steps .spec host (entry hk schedule) (body hk remaining p s) :=
  (entry_prefix hk schedule host).trans (segment_continuation ha hl .initial hp)

theorem trap_to_frame (w : List Val) (tail : List Admin) (s : Store (Fin k)) :
    Steps .spec host (wrap s (vals w ++ .trap :: tail)) (resultFrame s .trap) := by
  by_cases he : w = [] ∧ tail = []
  · simpa [wrap, resultFrame, he.1, he.2, vals, Result.toAdmin, Silmaril.Wasm.Execution.Runtime.Result.toCore] using
      (Relation.ReflTransGen.single (Step.ctxtFrame (Step.trapLabel (s := s) (f := frame k) (n := 0) (cont := []))) : Steps .spec host _ _)
  · have hn : w ≠ [] ∨ tail ≠ [] := not_and_or.mp he
    have hc : Step .spec host (wrap s (vals w ++ .trap :: tail)) (wrap s [.trap]) := by
      simpa only [wrap, List.append_assoc, List.singleton_append] using
        (Step.ctxtFrame (Step.ctxtLabel (Step.trapInstrs (s := s) (f := frame k) hn)) : Step .spec host _ _)
    exact Relation.ReflTransGen.head hc (Relation.ReflTransGen.single (.ctxtFrame .trapLabel))

theorem outcome_frame {R : CoreReplies k} {hk : Bound k} {schedule : List (Fin k)} {t : Store (Fin k)} {r : NativeResult}
    (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule) (hr : Outcome R schedule (store hk schedule) t r) :
    Steps .spec host (entry hk schedule) (resultFrame t r) := by
  cases hr with
  | @values p t hp =>
    apply (history_reached ha hl hp).trans
    apply Relation.ReflTransGen.single
    simpa [body, calls, wrap, resultFrame, CallSchedule.coreValues, CallSequence.coreValues, SequentialRaw.coreValues,
      Silmaril.Wasm.Execution.Runtime.Result.toCore, Result.toAdmin] using
      (Step.ctxtFrame (Step.labelVals (s := t) (f := frame k) (n := 0) (cont := []) (vs := CallSchedule.coreValues p)) : Step .spec host _ _)
  | @trap i remaining p s t hp hh =>
    have hc := SequentialRaw.generic_host_return s t (frame k) (CallSchedule.coreValues p) (calls hk remaining) i.val i .trap (hl _ _ _ _ hp)
      ((ha _ _ _ _ hp _ _).mpr ⟨.trap, hh, rfl⟩)
    apply (history_reached ha hl hp).trans
    apply Relation.ReflTransGen.head (by simpa [body, calls] using call_continuation_step hk i s (CallSchedule.coreValues p) (calls hk remaining) (hl _ _ _ _ hp))
    apply Relation.ReflTransGen.head hc
    exact trap_to_frame (CallSchedule.coreValues p) (calls hk remaining) t

theorem finishes_of_outcome {R : CoreReplies k} {hk : Bound k} {schedule : List (Fin k)} {t : Store (Fin k)} {r : NativeResult}
    (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule) (hr : Outcome R schedule (store hk schedule) t r)
    (hv : CallerStart.VoidResult r) : Entry.Finishes .spec host (entry hk schedule) (done t r) r.toCore := by
  have hc : Step .spec host (resultFrame t r) (done t r) := by
    cases r with
    | trap => exact .trapFrame
    | values p => have hz : p = [] := hv; subst p; exact .frameVals (vs := []) rfl
  exact ⟨(outcome_frame ha hl hr).trans (Relation.ReflTransGen.single hc), rfl⟩
end Silmaril.Wasm.V1.SOS.ImportFamily.Proofs
