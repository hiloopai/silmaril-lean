module
public import Silmaril.Wasm.V1.SOS.ImportFamilyNativeDivergence.Defs
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamilyNativeDivergence.Proofs
open ImportFamily ImportFamilyTransport Silmaril.Wasm.Execution.Runtime Silmaril.Wasm.V1.Execution
variable {k : Nat} {src : NativeHost k} {R : CoreReplies k} {hk : Bound k} {schedule : List (Fin k)}
variable {D : Fin k → Silmaril.Wasm.Execution.Core.Store (Fin k) → Prop}

theorem pending_prefix (hl : NativeLookup src hk schedule) {i : Fin k} {remaining : List (Fin k)} {p : Values} {s : NativeStore k}
    (hp : NativeHistory src hk schedule (i :: remaining) p s) :
    Steps src (NoStart.initial (prepared hk schedule)) (nativeParked hk i remaining p s) := by
  apply (native_history_reached hl hp).trans
  apply Relation.ReflTransGen.single
  simpa only [nativeBody, nativeParked, nativeWrap, nativeCalls, List.map_cons] using
    (CallNative.generic_call_step (host := src) s (nativeFrame k) p (nativeCalls hk remaining) (index hk i) (address i) (module_lookup hk i))

theorem host_divergence_step (i : Fin k) (s : NativeStore k) (p : Values) (tail : List Admin)
    (hf : s.funcs[i.val]? = some (.host ⟨[], []⟩ i)) (hd : src i s [] .diverged) :
    Step src (nativeWrap s (values p ++ .invoke (address i) :: tail))
      (nativeWrap s (values p ++ .invoke (address i) :: tail)) := by
  simpa only [nativeWrap, values, List.map_nil, List.nil_append, List.append_assoc, List.singleton_append] using
    (Step.frame (Step.label (Step.context (Step.invokeHostDiverges s (nativeFrame k) (address i) ⟨[], []⟩ i [] hf rfl hd) p tail) 0 []) 0 (nativeFrame k))

theorem site_divergence (hl : NativeLookup src hk schedule) {i : Fin k} {remaining : List (Fin k)} {p : Values} {s : NativeStore k}
    (hp : NativeHistory src hk schedule (i :: remaining) p s) (hd : src i s [] .diverged) :
    Diverges src (nativeParked hk i remaining p s) :=
  ⟨fun _ => nativeParked hk i remaining p s, rfl, fun _ => host_divergence_step i s p (nativeCalls hk remaining) (hl _ _ _ _ hp) hd⟩

theorem initial_divergence_of_reached (hl : NativeLookup src hk schedule) (hr : ReachedNativeD src hk schedule) :
    Diverges src (NoStart.initial (prepared hk schedule)) := by
  obtain ⟨i, remaining, p, s, hp, hd⟩ := hr
  exact InfiniteTrace.of_steps (pending_prefix hl hp) (site_divergence hl hp hd)

theorem instantiation_divergence_iff_initial :
    InstantiationDiverges src (input k) (sourceModule hk schedule) (supplied k) ↔ Diverges src (NoStart.initial (prepared hk schedule)) := by
  constructor
  · rintro ⟨_, _, p, hp, hd⟩
    rw [prepare_exact hk schedule] at hp
    cases Option.some.inj hp
    exact hd
  · intro hd
    exact ⟨valid hk schedule, imports hk schedule, prepared hk schedule, prepare_exact hk schedule, hd⟩

theorem native_of_reached (hl : NativeLookup src hk schedule) (hr : ReachedNativeD src hk schedule) :
    InstantiationDiverges src (input k) (sourceModule hk schedule) (supplied k) :=
  instantiation_divergence_iff_initial.mpr (initial_divergence_of_reached hl hr)

/-- D extends the SAME endpoint produced by the consistent returned history lift. -/
theorem reached_lift (hs : ReplyLift src R hk schedule) (hd : DLift src R D hk schedule)
    (hr : ImportFamilyDivergence.ReachedD R D hk schedule) : ReachedNativeD src hk schedule := by
  obtain ⟨i, remaining, p, cs, hp, hD⟩ := hr
  obtain ⟨ns, hn, hrel⟩ := history_lift hs hp
  exact ⟨i, remaining, p, ns, hn, hd i remaining p cs hp ns hn hrel hD⟩

/-- Necessity uses BOTH unchanged infinite adapters, not finite impossibility. -/
theorem transported_divergence {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics (Fin k)}
    {host : Silmaril.Wasm.Execution.Core.HostSemantics (Fin k)}
    (hl : HostSemantics.Compatible V1.Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host)
    (hn : InstantiationDiverges src (input k) (sourceModule hk schedule) (supplied k)) :
    Silmaril.Wasm.Execution.Core.Diverges .spec host (entry hk schedule) := by
  obtain ⟨c, hi, hd⟩ := (instantiationDiverges_toLime hl hn).toCore hc (bounds hk schedule)
  rw [supplied_toCore] at hi
  rw [instantiate_inv hk schedule hi] at hd
  exact hd

theorem divergence_iff {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics (Fin k)}
    {host : Silmaril.Wasm.Execution.Core.HostSemantics (Fin k)}
    (ha : Adequate host R hk schedule) (hlc : Lookup R hk schedule)
    (hD : ImportFamilyDivergence.DivergenceAdequate host R D hk schedule)
    (hs : ReplyLift src R hk schedule) (hd : DLift src R D hk schedule) (hln : NativeLookup src hk schedule)
    (hl : HostSemantics.Compatible V1.Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host) :
    InstantiationDiverges src (input k) (sourceModule hk schedule) (supplied k) ↔ ImportFamilyDivergence.ReachedD R D hk schedule := by
  constructor
  · intro hn
    exact (ImportFamilyDivergence.divergence_iff ha hlc hD).mp (transported_divergence hl hc hn)
  · intro hr
    exact native_of_reached hln (reached_lift hs hd hr)

/-- Reconstructs AN eligible actual native site, NOT the original arbitrary raw trace prefix. -/
theorem native_reached_iff {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics (Fin k)}
    {host : Silmaril.Wasm.Execution.Core.HostSemantics (Fin k)}
    (ha : Adequate host R hk schedule) (hlc : Lookup R hk schedule)
    (hD : ImportFamilyDivergence.DivergenceAdequate host R D hk schedule)
    (hs : ReplyLift src R hk schedule) (hd : DLift src R D hk schedule) (hln : NativeLookup src hk schedule)
    (hl : HostSemantics.Compatible V1.Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host) :
    InstantiationDiverges src (input k) (sourceModule hk schedule) (supplied k) ↔ ReachedNativeD src hk schedule := by
  constructor
  · intro hn
    exact reached_lift hs hd ((divergence_iff ha hlc hD hs hd hln hl hc).mp hn)
  · exact native_of_reached hln

/-- Existing finite observer-to-Instantiation link via sealed OUTER FRAME preservation. -/
theorem finite_run_iff (r : NativeResult) :
    (∃ d, Steps src (NoStart.initial (prepared hk schedule)) d ∧ d.code = result r) ↔
    ∃ nt, Instantiation src (input k) (sourceModule hk schedule) (supplied k) nt (moduleInstance k) r := by
  constructor
  · rintro ⟨⟨s, f, code⟩, hs, he⟩
    have hf := (Sealed.steps hs (sealed_invoke [] ⟨k⟩)).1
    change f = nativeFrame k at hf
    subst f
    change code = result r at he
    subst code
    exact ⟨s, valid hk schedule, imports hk schedule, prepared hk schedule, prepare_exact hk schedule, rfl, hs⟩
  · rintro ⟨nt, hn⟩
    obtain ⟨p, hp, hm, hs⟩ := hn.prepared
    rw [prepare_exact hk schedule] at hp
    cases Option.some.inj hp
    exact ⟨_, hs, rfl⟩
end Silmaril.Wasm.V1.SOS.ImportFamilyNativeDivergence.Proofs
