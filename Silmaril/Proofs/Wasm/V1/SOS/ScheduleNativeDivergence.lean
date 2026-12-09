module
public import Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.Defs
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.Proofs
open NativeSchedule Silmaril.Wasm.Execution.Runtime Silmaril.Wasm.V1.Execution
variable {src : NativeHost} {R : CallSchedule.Replies} {schedule : List Bool}
variable {D : Bool → Silmaril.Wasm.Execution.Core.Store Bool → Prop}

theorem pending_prefix (hl : Lookup src schedule) {b : Bool} {remaining : List Bool} {p : Values} {s : NativeStore}
    (hp : History src schedule (b :: remaining) p s) :
    Steps src (NoStart.initial (CallSchedule.prepared schedule)) (parked b remaining p s) := by
  apply (history_reached hl hp).trans
  apply Relation.ReflTransGen.single
  simpa only [body, parked, calls, List.map_cons] using call_step (host := src) b s p (calls remaining)

theorem host_divergence_step (b : Bool) (s : NativeStore) (p : Values) (tail : List Admin)
    (hf : s.funcs[(address b).value]? = some (.host ⟨[], []⟩ b)) (hd : src b s [] .diverged) :
    Step src (wrap s (values p ++ .invoke (address b) :: tail)) (wrap s (values p ++ .invoke (address b) :: tail)) := by
  simpa only [wrap, values, List.map_nil, List.nil_append, List.append_assoc, List.singleton_append] using
    (Step.frame (Step.label (Step.context (Step.invokeHostDiverges s frame (address b) ⟨[], []⟩ b [] hf rfl hd) p tail) 0 []) 0 frame)

theorem site_divergence (hl : Lookup src schedule) {b : Bool} {remaining : List Bool} {p : Values} {s : NativeStore}
    (hp : History src schedule (b :: remaining) p s) (hd : src b s [] .diverged) :
    Diverges src (parked b remaining p s) :=
  ⟨fun _ => parked b remaining p s, rfl, fun _ => host_divergence_step b s p (calls remaining) (hl _ _ _ _ hp) hd⟩

theorem initial_divergence_of_reached (hl : Lookup src schedule) (hr : ReachedNativeD src schedule) :
    Diverges src (NoStart.initial (CallSchedule.prepared schedule)) := by
  obtain ⟨b, remaining, p, s, hp, hd⟩ := hr
  exact InfiniteTrace.of_steps (pending_prefix hl hp) (site_divergence hl hp hd)

theorem instantiation_divergence_iff_initial :
    InstantiationDiverges src CallSchedule.input (CallSchedule.sourceModule schedule) [.func ⟨0⟩, .func ⟨1⟩] ↔
      Diverges src (NoStart.initial (CallSchedule.prepared schedule)) := by
  constructor
  · rintro ⟨_, _, p, hp, hd⟩
    rw [CallSchedule.prepare_exact schedule] at hp
    cases Option.some.inj hp
    exact hd
  · intro hd
    exact ⟨CallSchedule.valid schedule, CallSchedule.imports schedule, CallSchedule.prepared schedule,
      CallSchedule.prepare_exact schedule, hd⟩

theorem native_of_reached (hl : Lookup src schedule) (hr : ReachedNativeD src schedule) :
    InstantiationDiverges src CallSchedule.input (CallSchedule.sourceModule schedule) [.func ⟨0⟩, .func ⟨1⟩] :=
  instantiation_divergence_iff_initial.mpr (initial_divergence_of_reached hl hr)

theorem reached_lift (hs : ReplyLift src R schedule) (hd : DLift src R D schedule)
    (hr : ScheduleDivergence.ReachedD R D schedule) : ReachedNativeD src schedule := by
  obtain ⟨b, remaining, p, cs, hp, hD⟩ := hr
  obtain ⟨ns, hn, hrel⟩ := history_lift hs hp
  exact ⟨b, remaining, p, ns, hn, hd b remaining p cs hp ns hn hrel hD⟩

/-- Actual native infinite execution through BOTH unchanged infinite adapters. -/
theorem transported_divergence {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics Bool}
    {host : Silmaril.Wasm.Execution.Core.HostSemantics Bool}
    (hl : HostSemantics.Compatible V1.Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host)
    (hn : InstantiationDiverges src CallSchedule.input (CallSchedule.sourceModule schedule) [.func ⟨0⟩, .func ⟨1⟩]) :
    Silmaril.Wasm.Execution.Core.Diverges .spec host (CallSchedule.entry schedule) := by
  obtain ⟨c, hi, hd⟩ := (instantiationDiverges_toLime hl hn).toCore hc (CallSchedule.bounds schedule)
  rw [CallSchedule.instantiate_inv schedule hi] at hd
  exact hd

theorem divergence_iff {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics Bool}
    {host : Silmaril.Wasm.Execution.Core.HostSemantics Bool}
    (ha : CallSchedule.Adequate host R schedule) (hlc : CallSchedule.Lookup R schedule)
    (hD : ScheduleDivergence.DivergenceAdequate host R D schedule)
    (hs : ReplyLift src R schedule) (hd : DLift src R D schedule) (hln : Lookup src schedule)
    (hl : HostSemantics.Compatible V1.Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host) :
    InstantiationDiverges src CallSchedule.input (CallSchedule.sourceModule schedule) [.func ⟨0⟩, .func ⟨1⟩] ↔
      ScheduleDivergence.ReachedD R D schedule := by
  constructor
  · intro hn
    exact (ScheduleDivergence.divergence_iff ha hlc hD).mp (transported_divergence hl hc hn)
  · intro hr
    exact native_of_reached hln (reached_lift hs hd hr)

theorem native_reached_iff {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics Bool}
    {host : Silmaril.Wasm.Execution.Core.HostSemantics Bool}
    (ha : CallSchedule.Adequate host R schedule) (hlc : CallSchedule.Lookup R schedule)
    (hD : ScheduleDivergence.DivergenceAdequate host R D schedule)
    (hs : ReplyLift src R schedule) (hd : DLift src R D schedule) (hln : Lookup src schedule)
    (hl : HostSemantics.Compatible V1.Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host) :
    InstantiationDiverges src CallSchedule.input (CallSchedule.sourceModule schedule) [.func ⟨0⟩, .func ⟨1⟩] ↔ ReachedNativeD src schedule := by
  constructor
  · intro hn
    exact reached_lift hs hd ((divergence_iff ha hlc hD hs hd hln hl hc).mp hn)
  · exact native_of_reached hln

/-- Actual existing public finite observer; sealed invocation preserves the outer frame. -/
theorem finite_run_iff (r : NativeResult) :
    (∃ d, Steps src (NoStart.initial (CallSchedule.prepared schedule)) d ∧ d.code = result r) ↔
    ∃ nt, Instantiation src CallSchedule.input (CallSchedule.sourceModule schedule) [.func ⟨0⟩, .func ⟨1⟩]
      nt (CallSchedule.prepared schedule).module r := by
  constructor
  · rintro ⟨⟨s, f, code⟩, hs, he⟩
    have hf := (Sealed.steps hs (sealed_invoke [] ⟨2⟩)).1
    change f = frame at hf
    subst f
    change code = result r at he
    subst code
    exact ⟨s, CallSchedule.valid schedule, CallSchedule.imports schedule, CallSchedule.prepared schedule,
      CallSchedule.prepare_exact schedule, rfl, hs⟩
  · rintro ⟨nt, hn⟩
    obtain ⟨p, hp, hm, hs⟩ := hn.prepared
    rw [CallSchedule.prepare_exact schedule] at hp
    cases Option.some.inj hp
    exact ⟨_, hs, rfl⟩
end Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.Proofs
