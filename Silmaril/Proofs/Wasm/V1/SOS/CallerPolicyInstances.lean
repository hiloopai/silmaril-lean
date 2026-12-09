module
public import Silmaril.Wasm.V1.SOS.CallerPolicy.Defs
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.CallerPolicy.Proofs
open Silmaril.Wasm.Execution.Core

 theorem unchanged_adequate (Q : NativeResult → Prop) (D : Prop) :
    Adequate (HostTransport.coreHost Q D) (unchangedReplies Q) D := by
  constructor
  · intro t r
    constructor
    · rintro ⟨_, ht, q, hq, he⟩; exact ⟨q, ⟨hq, ht⟩, he⟩
    · rintro ⟨q, ⟨hq, ht⟩, he⟩; exact ⟨rfl, ht, q, hq, he⟩
  · exact ⟨And.right, fun hd => ⟨rfl, hd⟩⟩

 theorem unchanged_native_adequate (Q : NativeResult → Prop) (D : Prop) :
    NativeAdequate (HostTransport.runtimeHost Q D) (unchangedNative Q) D := by
  constructor
  · intro t r; simp [HostTransport.runtimeHost, unchangedNative, and_comm]
  · simp [HostTransport.runtimeHost]

 theorem unchanged_sound (Q : NativeResult → Prop) : ReplySound (unchangedReplies Q) (unchangedNative Q) := by
  rintro r t ⟨hr, rfl⟩
  exact ⟨CallerTransport.prepared.store, ⟨hr, rfl⟩, rfl⟩

 theorem added_adequate (A D : Prop) : Adequate (HostMutation.coreHost A D) (addedReplies A) D := by
  constructor
  · intro t r
    constructor
    · rintro ⟨_, ht, rfl, ha⟩; exact ⟨.trap, ⟨ha, rfl, ht⟩, rfl⟩
    · rintro ⟨q, ⟨ha, rfl, ht⟩, rfl⟩; exact ⟨rfl, ht, rfl, ha⟩
  · exact ⟨And.right, fun hd => ⟨rfl, hd⟩⟩

 theorem added_native_adequate (A D : Prop) : NativeAdequate (HostMutation.runtimeHost A D) (addedNative A) D := by
  constructor
  · intro t r; simp [HostMutation.runtimeHost, addedNative, HostMutation.after, CallerTransport.prepared,
      and_comm, and_left_comm, and_assoc]
  · simp [HostMutation.runtimeHost]

 theorem added_sound (A : Prop) : ReplySound (addedReplies A) (addedNative A) := by
  rintro r t ⟨ha, rfl, rfl⟩
  exact ⟨HostMutation.after, ⟨ha, rfl, rfl⟩, rfl⟩

 theorem mixed_adequate (D : Prop) : Adequate (mixedCore D) mixedReplies D := by
  constructor
  · intro t r
    constructor
    · rintro (h | h)
      · obtain ⟨q, ⟨hq, ht⟩, he⟩ := ((unchanged_adequate (fun q => q = .trap) D).returned t r).mp h
        exact ⟨q, ⟨hq, .inl ht⟩, he⟩
      · obtain ⟨q, ⟨_, hq, ht⟩, he⟩ := ((added_adequate True D).returned t r).mp h
        exact ⟨q, ⟨hq, .inr ht⟩, he⟩
    · rintro ⟨q, ⟨hq, ht | ht⟩, he⟩
      · exact .inl (((unchanged_adequate (fun q => q = .trap) D).returned t r).mpr ⟨q, ⟨hq, ht⟩, he⟩)
      · exact .inr (((added_adequate True D).returned t r).mpr ⟨q, ⟨trivial, hq, ht⟩, he⟩)
  · simp [mixedCore, HostTransport.coreHost, HostMutation.coreHost]

 theorem mixed_native_adequate (D : Prop) : NativeAdequate (mixedRuntime D) mixedNative D := by
  constructor
  · intro t r
    simp [mixedRuntime, HostTransport.runtimeHost, HostMutation.runtimeHost, mixedNative,
      HostMutation.after, CallerTransport.prepared, and_comm, and_or_left]
  · simp [mixedRuntime, HostTransport.runtimeHost, HostMutation.runtimeHost]

 theorem mixed_sound : ReplySound mixedReplies mixedNative := by
  rintro r t ⟨hr, ht | ht⟩
  · subst t; exact ⟨CallerTransport.prepared.store, ⟨hr, .inl rfl⟩, rfl⟩
  · subst t; exact ⟨HostMutation.after, ⟨hr, .inr rfl⟩, rfl⟩

 theorem mixed_lime_compatible (D : Prop) :
    Silmaril.Wasm.Execution.Runtime.HostSemantics.Compatible V1.Func.toLime (mixedRuntime D) (mixedRuntime D) := by
  intro h s args out ho
  rcases ho with ho | ho
  · exact .inl (HostTransport.lime_compatible (fun r => r = .trap) D h s args out ho)
  · exact .inr (HostMutation.lime_compatible True D h s args out ho)

 theorem mixed_core_compatible (D : Prop) : Silmaril.Wasm.Lime1.Execution.HostCompatible (mixedRuntime D) (mixedCore D) := by
  constructor
  · intro h s args t r ho hwf
    rcases ho with ho | ho
    · exact (HostTransport.core_compatible (fun r => r = .trap) D).1 h s args t r ho hwf
    · exact (HostMutation.core_compatible True D).1 h s args t r ho hwf
  · intro h s args out sc ho hs
    rcases ho with ho | ho
    · obtain ⟨o, hh, hm⟩ := (HostTransport.core_compatible (fun r => r = .trap) D).2 h s args out sc ho hs
      exact ⟨o, .inl hh, hm⟩
    · obtain ⟨o, hh, hm⟩ := (HostMutation.core_compatible True D).2 h s args out sc ho hs
      exact ⟨o, .inr hh, hm⟩
end Silmaril.Wasm.V1.SOS.CallerPolicy.Proofs
