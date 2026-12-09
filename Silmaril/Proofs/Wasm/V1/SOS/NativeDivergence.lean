module
public import Silmaril.Wasm.V1.SOS.NativeDivergence.Defs
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.NativeDivergence.Proofs
open CallNative Silmaril.Wasm.Execution.Runtime Silmaril.Wasm.V1.Execution
variable {src : NativeHost} {R : CallSequence.Replies} {n : Nat}
variable {D : Silmaril.Wasm.Execution.Core.Store Unit → Prop}

theorem pending_prefix (hl : Lookup src n) {k : Nat} {p : Values} {s : NativeStore}
    (hp : History src n (k+1) p s) : Steps src (NoStart.initial (CallSequence.prepared n)) (parked k p s) := by
  apply (history_reached hl hp).trans
  apply Relation.ReflTransGen.single
  simpa only [body, parked, calls, List.replicate_succ] using call_step (host := src) s p (calls k)

theorem host_divergence_step (s : NativeStore) (p : Values) (tail : List Admin)
    (hf : s.funcs[0]? = some (.host ⟨[], []⟩ ())) (hd : src () s [] .diverged) :
    Step src (wrap s (values p ++ .invoke ⟨0⟩ :: tail)) (wrap s (values p ++ .invoke ⟨0⟩ :: tail)) := by
  simpa only [wrap, values, List.map_nil, List.nil_append, List.append_assoc, List.singleton_append] using
    (Step.frame (Step.label (Step.context (Step.invokeHostDiverges s frame ⟨0⟩ ⟨[], []⟩ () [] hf rfl hd) p tail) 0 []) 0 frame)

theorem site_divergence (hl : Lookup src n) {k : Nat} {p : Values} {s : NativeStore}
    (hp : History src n (k+1) p s) (hd : src () s [] .diverged) : Diverges src (parked k p s) :=
  ⟨fun _ => parked k p s, rfl, fun _ => host_divergence_step s p (calls k) (hl _ _ _ hp) hd⟩

theorem initial_divergence_of_reached (hl : Lookup src n) (hr : ReachedNativeD src n) :
    Diverges src (NoStart.initial (CallSequence.prepared n)) := by
  obtain ⟨k, p, s, hp, hd⟩ := hr
  exact InfiniteTrace.of_steps (pending_prefix hl hp) (site_divergence hl hp hd)

theorem instantiation_divergence_iff_initial :
    InstantiationDiverges src HostTransport.nativeStore (CallSequence.sourceModule n) [.func ⟨0⟩] ↔
      Diverges src (NoStart.initial (CallSequence.prepared n)) := by
  constructor
  · rintro ⟨_, _, p, hp, hd⟩
    rw [CallSequence.prepare_exact n] at hp
    cases Option.some.inj hp
    exact hd
  · intro hd
    exact ⟨CallSequence.valid n, CallSequence.imports n, CallSequence.prepared n, CallSequence.prepare_exact n, hd⟩

theorem native_of_reached (hl : Lookup src n) (hr : ReachedNativeD src n) :
    InstantiationDiverges src HostTransport.nativeStore (CallSequence.sourceModule n) [.func ⟨0⟩] :=
  instantiation_divergence_iff_initial.mpr (initial_divergence_of_reached hl hr)

theorem reached_lift (hs : ReplyLift src R n) (hd : DLift src R D n) (hr : CallDivergence.ReachedD R D n) :
    ReachedNativeD src n := by
  obtain ⟨k, p, cs, hp, hD⟩ := hr
  obtain ⟨ns, hn, hrel⟩ := history_lift hs hp
  exact ⟨k, p, ns, hn, hd k p cs hp ns hn hrel hD⟩

/-- Existing infinite/InstantiationDiverges bridges, not finite-result inference. -/
theorem transported_divergence {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics Unit}
    {host : Silmaril.Wasm.Execution.Core.HostSemantics Unit}
    (hl : HostSemantics.Compatible V1.Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host)
    (hn : InstantiationDiverges src HostTransport.nativeStore (CallSequence.sourceModule n) [.func ⟨0⟩]) :
    Silmaril.Wasm.Execution.Core.Diverges .spec host (CallSequence.entry n) := by
  obtain ⟨c, hi, hd⟩ := (instantiationDiverges_toLime hl hn).toCore hc (CallSequence.bounds n)
  rw [CallSequence.instantiate_inv n hi] at hd
  exact hd

theorem divergence_iff {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics Unit}
    {host : Silmaril.Wasm.Execution.Core.HostSemantics Unit}
    (ha : CallSequence.Adequate host R n) (hlc : CallSequence.Lookup R n)
    (hD : CallDivergence.DivergenceAdequate host R D n)
    (hs : ReplyLift src R n) (hd : DLift src R D n) (hln : Lookup src n)
    (hl : HostSemantics.Compatible V1.Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host) :
    InstantiationDiverges src HostTransport.nativeStore (CallSequence.sourceModule n) [.func ⟨0⟩] ↔
      CallDivergence.ReachedD R D n := by
  constructor
  · intro hn
    exact (CallDivergence.divergence_iff ha hlc hD).mp (transported_divergence hl hc hn)
  · intro hr
    exact native_of_reached hln (reached_lift hs hd hr)

theorem native_reached_iff {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics Unit}
    {host : Silmaril.Wasm.Execution.Core.HostSemantics Unit}
    (ha : CallSequence.Adequate host R n) (hlc : CallSequence.Lookup R n)
    (hD : CallDivergence.DivergenceAdequate host R D n)
    (hs : ReplyLift src R n) (hd : DLift src R D n) (hln : Lookup src n)
    (hl : HostSemantics.Compatible V1.Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host) :
    InstantiationDiverges src HostTransport.nativeStore (CallSequence.sourceModule n) [.func ⟨0⟩] ↔ ReachedNativeD src n := by
  constructor
  · intro hn
    exact reached_lift hs hd ((divergence_iff ha hlc hD hs hd hln hl hc).mp hn)
  · exact native_of_reached hln

/-- Bridge actual public finite observations to native Instantiation: sealed
invocation frame preservation rules out a spurious final caller frame. -/
theorem finite_run_iff (r : NativeResult) :
    (∃ d, Steps src (NoStart.initial (CallSequence.prepared n)) d ∧ d.code = result r) ↔
    ∃ nt, Instantiation src HostTransport.nativeStore (CallSequence.sourceModule n) [.func ⟨0⟩]
      nt (CallSequence.prepared n).module r := by
  constructor
  · rintro ⟨⟨s, f, code⟩, hs, he⟩
    have hf := (Sealed.steps hs (sealed_invoke [] ⟨1⟩)).1
    change f = frame at hf
    subst f
    change code = result r at he
    subst code
    exact ⟨s, CallSequence.valid n, CallSequence.imports n, CallSequence.prepared n, CallSequence.prepare_exact n, rfl, hs⟩
  · rintro ⟨nt, hn⟩
    obtain ⟨p, hp, hm, hs⟩ := hn.prepared
    rw [CallSequence.prepare_exact n] at hp
    cases Option.some.inj hp
    exact ⟨_, hs, rfl⟩
end Silmaril.Wasm.V1.SOS.NativeDivergence.Proofs
