module
public import Silmaril.Wasm.V1.SOS.ImportFamilyNativeDivergence.Defs
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeDivergence.Native
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeDivergence.Observations
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamilyNativeDivergence.Proofs
open ImportFamily ImportFamilyTransport ImportFamilyDivergence Silmaril.Wasm.Execution.Runtime
variable {k : Nat}

theorem runtime_returned_iff {Code : Type} (reply : Fin k → Nat → NativeResult) (D : Fin k → Nat → Prop)
    (i : Fin k) (s t : Silmaril.Wasm.Execution.Runtime.Store Code (Fin k)) (args : List Value) (r : NativeResult) :
    runtimeDHost reply D i s args (.returned t r) ↔ runtimeHost reply i s args (.returned t r) := by
  constructor
  · rintro (h | ⟨_, he, _⟩)
    · exact h
    · cases he
  · exact Or.inl

theorem model_history_pure (reply : Fin k → Nat → NativeResult) (D : Fin k → Nat → Prop)
    {hk : Bound k} {schedule remaining : List (Fin k)} {p : Values} {s : NativeStore k}
    (h : NativeHistory (runtimeDHost reply D) hk schedule remaining p s) : NativeHistory (runtimeHost reply) hk schedule remaining p s := by
  induction h with
  | initial => exact .initial
  | @values i remaining p q cs ct prior hr ih => exact .values ih ((runtime_returned_iff reply D i cs ct [] (.values q)).mp hr)

theorem model_history_embed (reply : Fin k → Nat → NativeResult) (D : Fin k → Nat → Prop)
    {hk : Bound k} {schedule remaining : List (Fin k)} {p : Values} {s : NativeStore k}
    (h : NativeHistory (runtimeHost reply) hk schedule remaining p s) : NativeHistory (runtimeDHost reply D) hk schedule remaining p s := by
  induction h with
  | initial => exact .initial
  | values _ hr ih => exact .values ih (Or.inl hr)

theorem model_lookup (reply : Fin k → Nat → NativeResult) (D : Fin k → Nat → Prop) (hk : Bound k) (schedule : List (Fin k)) :
    NativeLookup (runtimeDHost reply D) hk schedule := by
  intro i remaining p s h
  exact runtime_lookup reply hk schedule i remaining p s (model_history_pure reply D h)

theorem runtime_compatible (reply : Fin k → Nat → NativeResult) (D : Fin k → Nat → Prop) :
    HostSemantics.Compatible V1.Func.toLime (runtimeDHost reply D) (runtimeDHost reply D) := by
  intro i s args out ho
  rcases ho with ho | ⟨rfl, rfl, hD⟩
  · exact Or.inl ((ImportFamilyTransport.runtime_compatible reply) i s args out ho)
  · exact Or.inr ⟨rfl, rfl, hD⟩

theorem core_compatible (reply : Fin k → Nat → NativeResult) (D : Fin k → Nat → Prop) :
    Silmaril.Wasm.Lime1.Execution.HostCompatible (runtimeDHost reply D) (updatingDHost reply D) := by
  constructor
  · intro i s args t r ho hwf
    exact (ImportFamilyTransport.core_compatible reply).1 i s args t r ((runtime_returned_iff reply D i s t args r).mp ho) hwf
  · intro i s args out sc ho hs
    rcases ho with ho | ⟨rfl, rfl, hD⟩
    · obtain ⟨out', hh, hsim⟩ := (ImportFamilyTransport.core_compatible reply).2 i s args out sc ho hs
      exact ⟨out', Or.inl hh, hsim⟩
    · have hlen : sc.globals.length = s.globals.length := by
        have hh := congrArg (fun t : Silmaril.Wasm.Execution.Core.Store (Fin k) => t.globals.length) hs
        simpa only [Silmaril.Wasm.Lime1.Execution.ToCore.Store.erase, Silmaril.Wasm.Execution.Runtime.Store.toCore, List.length_map] using hh
      exact ⟨.diverged, Or.inr ⟨rfl, rfl, hlen.symm ▸ hD⟩, trivial⟩

theorem model_reply_lift (reply : Fin k → Nat → NativeResult) (D : Fin k → Nat → Prop) (hk : Bound k) (schedule : List (Fin k)) :
    ReplyLift (runtimeDHost reply D) (updatingReplies reply) hk schedule := by
  intro i remaining p cs hc ns hn hrel r ct hr
  obtain ⟨nt, hh, ht⟩ := ImportFamilyTransport.runtime_reply_lift reply hk schedule i remaining p cs hc ns (model_history_pure reply D hn) hrel r ct hr
  exact ⟨nt, Or.inl hh, ht⟩

theorem model_D_lift (reply : Fin k → Nat → NativeResult) (D : Fin k → Nat → Prop) (hk : Bound k) (schedule : List (Fin k)) :
    DLift (runtimeDHost reply D) (updatingReplies reply) (fun i s => D i s.globals.length) hk schedule := by
  intro i remaining p cs hc ns hn hrel hD
  exact Or.inr ⟨rfl, rfl, (related_length hrel) ▸ hD⟩

theorem model_divergence_iff (reply : Fin k → Nat → NativeResult) (D : Fin k → Nat → Prop) (hk : Bound k) (schedule : List (Fin k)) :
    V1.Execution.InstantiationDiverges (runtimeDHost reply D) (input k) (sourceModule hk schedule) (supplied k) ↔
      ReachedD (updatingReplies reply) (fun i s => D i s.globals.length) hk schedule :=
  divergence_iff (updating_return_adequate reply D hk schedule) (updating_lookup reply hk schedule) (updating_D_adequate reply D hk schedule)
    (model_reply_lift reply D hk schedule) (model_D_lift reply D hk schedule) (model_lookup reply D hk schedule)
    (runtime_compatible reply D) (core_compatible reply D)

theorem model_observations (reply : Fin k → Nat → NativeResult) (D : Fin k → Nat → Prop) (hk : Bound k) (schedule : List (Fin k)) :
    Behaviour.mapSet Value.toCore (V1.Execution.behavioursOf (runtimeDHost reply D) (NoStart.initial (prepared hk schedule))) =
      Silmaril.Wasm.Execution.Core.behavioursOf .spec (updatingDHost reply D) (entry hk schedule) :=
  observations (updating_return_adequate reply D hk schedule) (updating_lookup reply hk schedule) (updating_D_adequate reply D hk schedule)
    (model_reply_lift reply D hk schedule) (model_D_lift reply D hk schedule) (model_lookup reply D hk schedule)
    (runtime_compatible reply D) (core_compatible reply D)

theorem model_native_cases (reply : Fin k → Nat → NativeResult) (D : Fin k → Nat → Prop) (hk : Bound k) (schedule : List (Fin k)) (b : Behaviour Value) :
    b ∈ V1.Execution.behavioursOf (runtimeDHost reply D) (NoStart.initial (prepared hk schedule)) ↔
      ((∃ t, Outcome (updatingReplies reply) schedule (store hk schedule) t .trap) ∧ b = .traps) ∨
      ((∃ t, Outcome (updatingReplies reply) schedule (store hk schedule) t (.values [])) ∧ b = .returns []) ∨
      (ReachedD (updatingReplies reply) (fun i s => D i s.globals.length) hk schedule ∧ b = .diverges) :=
  native_behaviour_cases (updating_return_adequate reply D hk schedule) (updating_lookup reply hk schedule) (updating_D_adequate reply D hk schedule)
    (model_reply_lift reply D hk schedule) (model_D_lift reply D hk schedule) (model_lookup reply D hk schedule)
    (runtime_compatible reply D) (core_compatible reply D) b
end Silmaril.Wasm.V1.SOS.ImportFamilyNativeDivergence.Proofs
