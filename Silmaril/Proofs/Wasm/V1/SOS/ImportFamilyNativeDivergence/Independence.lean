module
public import Silmaril.Wasm.V1.SOS.ImportFamilyNativeDivergence.Defs
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeDivergence.Native
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamilyNativeDivergence.Proofs
open ImportFamily ImportFamilyTransport ImportFamilyDivergence Silmaril.Wasm.Execution.Runtime
variable {k : Nat}

/-- Unilateral matching permits target-only D, independently of returned lifting. -/
theorem finite_core_compatible (reply : Fin k → Nat → NativeResult) (D : Fin k → Nat → Prop) :
    Silmaril.Wasm.Lime1.Execution.HostCompatible (runtimeHost reply) (updatingDHost reply D) := by
  constructor
  · exact (ImportFamilyTransport.core_compatible reply).1
  · intro i s args out cs ho hs
    obtain ⟨out', hh, hsim⟩ := (ImportFamilyTransport.core_compatible reply).2 i s args out cs ho hs
    exact ⟨out', Or.inl hh, hsim⟩

theorem independence_actual_site :
    NativeHistory (runtimeHost wordReply) threeBound mixed [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] nativeFirst ∧
    StoreRel nativeFirst mixedFirst ∧
    V1.Execution.Steps (runtimeHost wordReply) (NoStart.initial (prepared threeBound mixed))
      (nativeParked threeBound ⟨2, by decide⟩ [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] nativeFirst) := by
  have hn : NativeHistory (runtimeHost wordReply) threeBound mixed [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] nativeFirst := .values .initial ⟨rfl, rfl⟩
  exact ⟨hn, related_bump _ (initial_related threeBound mixed), pending_prefix (runtime_lookup wordReply threeBound mixed) hn⟩

theorem no_D_lift : ¬ DLift (runtimeHost wordReply) (updatingReplies wordReply)
    (fun i s => atTwoOne i s.globals.length) threeBound mixed := by
  intro hl
  have ho := hl ⟨2, by decide⟩ [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] mixedFirst
    (ImportFamilyTransport.mixed_first_history wordReply rfl) nativeFirst independence_actual_site.1 independence_actual_site.2.1 ⟨rfl, rfl⟩
  cases ho.2

theorem forward_reply_not_D_lift :
    HostSemantics.Compatible V1.Func.toLime (runtimeHost (wordReply : Fin 3 → Nat → NativeResult)) (runtimeHost wordReply) ∧
    Silmaril.Wasm.Lime1.Execution.HostCompatible (runtimeHost (wordReply : Fin 3 → Nat → NativeResult)) (updatingDHost wordReply atTwoOne) ∧
    ReplyLift (runtimeHost wordReply) (updatingReplies wordReply) threeBound mixed ∧
    NativeLookup (runtimeHost wordReply) threeBound mixed ∧ Lookup (updatingReplies wordReply) threeBound mixed ∧
    ¬ DLift (runtimeHost wordReply) (updatingReplies wordReply) (fun i s => atTwoOne i s.globals.length) threeBound mixed :=
  ⟨ImportFamilyTransport.runtime_compatible wordReply, finite_core_compatible wordReply atTwoOne,
    runtime_reply_lift wordReply threeBound mixed, runtime_lookup wordReply threeBound mixed, updating_lookup wordReply threeBound mixed, no_D_lift⟩

/-- Independent global no-D proof through BOTH infinite adapters and the actual Core trace classifier. -/
theorem finite_source_no_native_divergence (reply : Fin k → Nat → NativeResult) (hk : Bound k) (schedule : List (Fin k)) :
    ¬ V1.Execution.InstantiationDiverges (runtimeHost reply) (input k) (sourceModule hk schedule) (supplied k) := by
  intro hn
  have hd : DivergenceAdequate (updatingHost reply) (updatingReplies reply) (fun _ _ => False) hk schedule := by
    intro i remaining p s hp
    constructor
    · rintro ⟨_, he⟩; cases he
    · exact False.elim
  obtain ⟨i, remaining, p, s, hp, hf⟩ :=
    (ImportFamilyDivergence.divergence_iff (updating_adequate reply hk schedule) (updating_lookup reply hk schedule) hd).mp
      (transported_divergence (ImportFamilyTransport.runtime_compatible reply) (ImportFamilyTransport.core_compatible reply) hn)
  exact hf

theorem independence_divergence_gap :
    Silmaril.Wasm.Execution.Core.Diverges .spec (updatingDHost wordReply atTwoOne) (entry threeBound mixed) ∧
    ¬ V1.Execution.InstantiationDiverges (runtimeHost wordReply) (input 3) (sourceModule threeBound mixed) (supplied 3) :=
  ⟨middle_divergence, finite_source_no_native_divergence wordReply threeBound mixed⟩
end Silmaril.Wasm.V1.SOS.ImportFamilyNativeDivergence.Proofs
