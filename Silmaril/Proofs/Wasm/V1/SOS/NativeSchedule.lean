module
public import Silmaril.Wasm.V1.SOS.NativeSchedule.Defs
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.NativeSchedule.Proofs
open Silmaril.Wasm.Execution.Runtime Silmaril.Wasm.V1.Execution
variable {host : NativeHost} {schedule : List Bool}

theorem module_lookup (b : Bool) : frame.module.funcs[(CallSchedule.index b).toNat]? = some (address b) := by
  cases b <;> rfl

theorem call_step (b : Bool) (s : NativeStore) (p : Values) (tail : List Admin) :
    Step host (wrap s (values p ++ .source (.call (CallSchedule.index b)) :: tail))
      (wrap s (values p ++ .invoke (address b) :: tail)) :=
  CallNative.generic_call_step s frame p tail (CallSchedule.index b) (address b) (module_lookup b)

theorem host_return (b : Bool) (s t : NativeStore) (p : Values) (tail : List Admin) (r : NativeResult)
    (hf : s.funcs[(address b).value]? = some (.host ⟨[], []⟩ b)) (hh : host b s [] (.returned t r)) :
    Step host (wrap s (values p ++ .invoke (address b) :: tail)) (wrap t (values p ++ result r ++ tail)) :=
  CallNative.generic_host_return s t frame p tail (address b) b r hf hh

theorem continuation_values (b : Bool) (s t : NativeStore) (p q : Values) (tail : List Admin)
    (hf : s.funcs[(address b).value]? = some (.host ⟨[], []⟩ b)) (hh : host b s [] (.returned t (.values q))) :
    Steps host (wrap s (values p ++ .source (.call (CallSchedule.index b)) :: tail)) (wrap t (values (p++q) ++ tail)) :=
  CallNative.generic_continuation_values s t frame p q tail (CallSchedule.index b) (address b) b (module_lookup b) hf hh

theorem clear_trap (t : NativeStore) (p : Values) (tail : List Admin) :
    Steps host (wrap t (values p ++ .trap :: tail)) (wrap t [.trap]) :=
  CallNative.generic_clear_trap t frame p tail

theorem continuation_trap (b : Bool) (s t : NativeStore) (p : Values) (tail : List Admin)
    (hf : s.funcs[(address b).value]? = some (.host ⟨[], []⟩ b)) (hh : host b s [] (.returned t .trap)) :
    Steps host (wrap s (values p ++ .source (.call (CallSchedule.index b)) :: tail)) (wrap t [.trap]) :=
  CallNative.generic_continuation_trap s t frame p tail (CallSchedule.index b) (address b) b (module_lookup b) hf hh

theorem segment_trans {a b c : List Bool} {p q r : Values} {s t u : NativeStore}
    (h₁ : Segment host a p s b q t) (h₂ : Segment host b q t c r u) : Segment host a p s c r u := by
  induction h₂ with
  | initial => exact h₁
  | values _ hh ih => exact .values ih hh

theorem segment_suffix {a b : List Bool} {p q : Values} {s t : NativeStore}
    (h : Segment host a p s b q t) : b.IsSuffix a := by
  induction h with
  | initial => exact ⟨[], rfl⟩
  | @values head rest p q s t prior reply ih =>
    obtain ⟨xs, hx⟩ := ih
    exact ⟨xs ++ [head], by simpa only [List.append_assoc, List.singleton_append] using hx⟩

theorem lookup_of_after (h : LookupAfter host schedule) : Lookup host schedule := by
  intro b remaining p s hp
  cases hp with
  | initial => cases b <;> rfl
  | values prior hh => exact h _ _ _ _ _ _ _ prior hh

theorem segment_continuation {a b : List Bool} {p q : Values} {s t : NativeStore}
    (h : Segment host a p s b q t)
    (hl : ∀ head remaining v u, Segment host a p s (head :: remaining) v u →
      u.funcs[(address head).value]? = some (.host ⟨[], []⟩ head)) :
    Steps host (body a p s) (body b q t) := by
  induction h with
  | initial => exact .refl
  | @values head rest p q s t prior hh ih =>
    have hc := continuation_values head s t p q (calls rest) (hl _ _ _ _ prior) hh
    exact ih.trans (by simpa only [body, calls, List.map_cons] using hc)

theorem initial_body (schedule : List Bool) (host : NativeHost) :
    Step host (NoStart.initial (CallSchedule.prepared schedule)) (body schedule [] (CallSchedule.prepared schedule).store) := by
  simpa [NoStart.initial, CallSchedule.prepared, CallSchedule.function, body, calls, wrap, frame,
    values, expression, List.map_map, Function.comp_def] using
    (Step.invokeWasm (host := host) (CallSchedule.prepared schedule).store frame ⟨2⟩ ⟨[], []⟩
      CallSchedule.moduleInstance (CallSchedule.function schedule) [] rfl rfl (by decide))

theorem history_reached (hl : Lookup host schedule) {remaining : List Bool} {p : Values} {s : NativeStore}
    (hp : History host schedule remaining p s) : Steps host (NoStart.initial (CallSchedule.prepared schedule)) (body remaining p s) :=
  (Relation.ReflTransGen.single (initial_body schedule host)).trans (segment_continuation hp hl)

theorem outcome_frame (hl : Lookup host schedule) {t : NativeStore} {r : NativeResult} (hr : Outcome host schedule t r) :
    Steps host (NoStart.initial (CallSchedule.prepared schedule)) (resultFrame t r) := by
  cases hr with
  | @values p t hp =>
    apply (history_reached hl hp).trans
    apply Relation.ReflTransGen.single
    simpa only [body, calls, List.map_nil, List.append_nil, wrap, resultFrame, result] using
      (Step.frame (Step.pure (host := host) t frame (.labelDone 0 [] p)) 0 frame)
  | @trap b remaining p s t hp hh =>
    have hc : Steps host (body (b :: remaining) p s) (wrap t [.trap]) := by
      simpa only [body, calls, List.map_cons] using continuation_trap b s t p (calls remaining) (hl _ _ _ _ hp) hh
    exact (history_reached hl hp).trans (hc.trans
      (Relation.ReflTransGen.single (.frame (.pure _ _ (.labelTrap 0 [])) 0 frame)))

theorem instantiate_of_outcome (hl : Lookup host schedule) {t : NativeStore} {r : NativeResult}
    (hr : Outcome host schedule t r) (hv : CallerStart.VoidResult r) :
    Instantiation host CallSchedule.input (CallSchedule.sourceModule schedule) [.func ⟨0⟩, .func ⟨1⟩]
      t (CallSchedule.prepared schedule).module r := by
  have hc : Step host (resultFrame t r) (done t r) := by
    cases r with
    | trap => exact .pure _ _ (.frameTrap 0 frame)
    | values p =>
      change p = [] at hv
      subst p
      exact .pure _ _ (.frameDone 0 frame [] rfl)
  exact ⟨CallSchedule.valid schedule, CallSchedule.imports schedule, CallSchedule.prepared schedule, CallSchedule.prepare_exact schedule, rfl,
    (outcome_frame hl hr).trans (Relation.ReflTransGen.single hc)⟩
end Silmaril.Wasm.V1.SOS.NativeSchedule.Proofs
