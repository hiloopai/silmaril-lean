module
public import Silmaril.Wasm.V1.SOS.ImportFamilyNativeTraces.Defs
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeTraces.Divergence
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeTraces.Models
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeTraces.Positive
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamilyNativeTraces.Proofs
open ImportFamily ImportFamilyNativeFinite Silmaril.Wasm.Execution.Runtime V1.Execution

theorem runtime_no_divergence {k : Nat} (reply : Fin k → Nat → NativeResult) (hk : Bound k) (schedule : List (Fin k)) :
    ¬ Diverges (runtimeHost reply) (NoStart.initial (prepared hk schedule)) := by
  intro h
  obtain ⟨i, remaining, p, s, _, hd⟩ := (divergence_iff (actual_adequate (runtimeHost reply) hk schedule) (runtime_lookup reply hk schedule)).mp h
  simp [runtimeHost] at hd

/-- Both returned adequacy and precise lookup hold, yet native D adequacy fails at an ACTUAL noninitial site. -/
theorem returned_not_D_adequacy :
    Adequate (runtimeHost wordReply) (nativeReplies (runtimeHost wordReply)) threeBound mixed ∧
    Lookup (nativeReplies (runtimeHost wordReply)) threeBound mixed ∧
    Steps (runtimeHost wordReply) (NoStart.initial (prepared threeBound mixed)) (sampleTrace 4) ∧
    ¬ DivergenceAdequate (runtimeHost wordReply) (nativeReplies (runtimeHost wordReply))
      (fun i s => atTwoOne i s.globals.length) threeBound mixed := by
  refine ⟨actual_adequate _ _ _, runtime_lookup _ _ _, pending_prefix (actual_adequate _ _ _) (runtime_lookup wordReply threeBound mixed) first_history, ?_⟩
  intro hD
  have hd := (hD ⟨2, by decide⟩ _ _ _ first_history).mpr (show atTwoOne (⟨2, by decide⟩ : Fin 3) first.globals.length from ⟨rfl, rfl⟩)
  simp [runtimeHost] at hd

theorem independent_global_gap :
    Diverges (nativeDHost wordReply twoSites) (NoStart.initial (prepared threeBound mixed)) ∧
    ¬ Diverges (runtimeHost wordReply) (NoStart.initial (prepared threeBound mixed)) :=
  ⟨sample_divergence, runtime_no_divergence wordReply threeBound mixed⟩

theorem sample_instantiation_divergence : InstantiationDiverges (nativeDHost wordReply twoSites)
    (input 3) (sourceModule threeBound mixed) (supplied 3) := by
  have ha := model_returned_adequate wordReply twoSites threeBound mixed
  have hl := runtime_lookup wordReply threeBound mixed
  exact (instantiation_divergence_iff ha hl).mpr ((divergence_iff ha hl).mp sample_divergence)

theorem singleton_instantiation_divergence {k : Nat} (reply : Fin k → Nat → NativeResult) (D : Fin k → Nat → Prop)
    (hk : Bound k) (i : Fin k) (hD : D i 0) :
    InstantiationDiverges (nativeDHost reply D) (input k) (sourceModule hk [i]) (supplied k) :=
  (instantiation_divergence_iff (model_returned_adequate reply D hk [i]) (runtime_lookup reply hk [i])).mpr
    ⟨i, [], [], (prepared hk [i]).store, .initial, .inr ⟨rfl, rfl, hD⟩⟩
end Silmaril.Wasm.V1.SOS.ImportFamilyNativeTraces.Proofs
