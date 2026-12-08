module
public import Silmaril.Wasm.V1.SOS.ImportFamilyNativeDivergence.Defs
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeDivergence.Native
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeDivergence.Observations
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeDivergence.Models
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeDivergence.Positive
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeDivergence.Negative
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeDivergence.Absence
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeDivergence.Independence
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamilyNativeDivergence
section
open ImportFamily ImportFamilyTransport Silmaril.Wasm.Execution.Runtime Silmaril.Wasm.V1.Execution
variable {k : Nat} {src : NativeHost k} {R : CoreReplies k} {hk : Bound k} {schedule : List (Fin k)}
variable {D : Fin k → Silmaril.Wasm.Execution.Core.Store (Fin k) → Prop}


theorem pending_prefix (hl : NativeLookup src hk schedule) {i : Fin k} {remaining : List (Fin k)} {p : Values} {s : NativeStore k}
    (hp : NativeHistory src hk schedule (i :: remaining) p s) :
    Steps src (NoStart.initial (prepared hk schedule)) (nativeParked hk i remaining p s) :=
  Proofs.pending_prefix hl hp

theorem host_divergence_step (i : Fin k) (s : NativeStore k) (p : Values) (tail : List Admin)
    (hf : s.funcs[i.val]? = some (.host ⟨[], []⟩ i)) (hd : src i s [] .diverged) :
    Step src (nativeWrap s (values p ++ .invoke (address i) :: tail))
      (nativeWrap s (values p ++ .invoke (address i) :: tail)) :=
  Proofs.host_divergence_step i s p tail hf hd

theorem site_divergence (hl : NativeLookup src hk schedule) {i : Fin k} {remaining : List (Fin k)} {p : Values} {s : NativeStore k}
    (hp : NativeHistory src hk schedule (i :: remaining) p s) (hd : src i s [] .diverged) :
    Diverges src (nativeParked hk i remaining p s) :=
  Proofs.site_divergence hl hp hd

theorem initial_divergence_of_reached (hl : NativeLookup src hk schedule) (hr : ReachedNativeD src hk schedule) :
    Diverges src (NoStart.initial (prepared hk schedule)) :=
  Proofs.initial_divergence_of_reached hl hr

theorem instantiation_divergence_iff_initial :
    InstantiationDiverges src (input k) (sourceModule hk schedule) (supplied k) ↔ Diverges src (NoStart.initial (prepared hk schedule)) :=
  Proofs.instantiation_divergence_iff_initial

theorem native_of_reached (hl : NativeLookup src hk schedule) (hr : ReachedNativeD src hk schedule) :
    InstantiationDiverges src (input k) (sourceModule hk schedule) (supplied k) :=
  Proofs.native_of_reached hl hr

theorem reached_lift (hs : ReplyLift src R hk schedule) (hd : DLift src R D hk schedule)
    (hr : ImportFamilyDivergence.ReachedD R D hk schedule) : ReachedNativeD src hk schedule :=
  Proofs.reached_lift hs hd hr

theorem transported_divergence {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics (Fin k)}
    {host : Silmaril.Wasm.Execution.Core.HostSemantics (Fin k)}
    (hl : HostSemantics.Compatible V1.Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host)
    (hn : InstantiationDiverges src (input k) (sourceModule hk schedule) (supplied k)) :
    Silmaril.Wasm.Execution.Core.Diverges .spec host (entry hk schedule) :=
  Proofs.transported_divergence hl hc hn

theorem divergence_iff {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics (Fin k)}
    {host : Silmaril.Wasm.Execution.Core.HostSemantics (Fin k)}
    (ha : Adequate host R hk schedule) (hlc : Lookup R hk schedule)
    (hD : ImportFamilyDivergence.DivergenceAdequate host R D hk schedule)
    (hs : ReplyLift src R hk schedule) (hd : DLift src R D hk schedule) (hln : NativeLookup src hk schedule)
    (hl : HostSemantics.Compatible V1.Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host) :
    InstantiationDiverges src (input k) (sourceModule hk schedule) (supplied k) ↔ ImportFamilyDivergence.ReachedD R D hk schedule :=
  Proofs.divergence_iff ha hlc hD hs hd hln hl hc

theorem native_reached_iff {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics (Fin k)}
    {host : Silmaril.Wasm.Execution.Core.HostSemantics (Fin k)}
    (ha : Adequate host R hk schedule) (hlc : Lookup R hk schedule)
    (hD : ImportFamilyDivergence.DivergenceAdequate host R D hk schedule)
    (hs : ReplyLift src R hk schedule) (hd : DLift src R D hk schedule) (hln : NativeLookup src hk schedule)
    (hl : HostSemantics.Compatible V1.Func.toLime src lime)
    (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host) :
    InstantiationDiverges src (input k) (sourceModule hk schedule) (supplied k) ↔ ReachedNativeD src hk schedule :=
  Proofs.native_reached_iff ha hlc hD hs hd hln hl hc

theorem finite_run_iff (r : NativeResult) :
    (∃ d, Steps src (NoStart.initial (prepared hk schedule)) d ∧ d.code = result r) ↔
    ∃ nt, Instantiation src (input k) (sourceModule hk schedule) (supplied k) nt (moduleInstance k) r :=
  Proofs.finite_run_iff r

end
section
open ImportFamily ImportFamilyTransport Silmaril.Wasm.Execution.Runtime
variable {k : Nat} {src : NativeHost k} {R : CoreReplies k} {hk : Bound k} {schedule : List (Fin k)}
variable {D : Fin k → Silmaril.Wasm.Execution.Core.Store (Fin k) → Prop}
variable {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics (Fin k)} {host : Silmaril.Wasm.Execution.Core.HostSemantics (Fin k)}
variable (ha : Adequate host R hk schedule) (hlc : Lookup R hk schedule)
variable (hD : ImportFamilyDivergence.DivergenceAdequate host R D hk schedule)
include ha hlc hD


theorem core_behaviour_cases (b : Behaviour Silmaril.Wasm.Execution.Core.Val) :
    b ∈ Silmaril.Wasm.Execution.Core.behavioursOf .spec host (entry hk schedule) ↔
      ((∃ t, Outcome R schedule (store hk schedule) t .trap) ∧ b = .traps) ∨
      ((∃ t, Outcome R schedule (store hk schedule) t (.values [])) ∧ b = .returns []) ∨
      (ImportFamilyDivergence.ReachedD R D hk schedule ∧ b = .diverges) :=
  Proofs.core_behaviour_cases ha hlc hD b

variable (hs : ReplyLift src R hk schedule) (hd : DLift src R D hk schedule) (hln : NativeLookup src hk schedule)
variable (hl : HostSemantics.Compatible V1.Func.toLime src lime) (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host)
include hs hd hln hl hc
theorem native_behaviour_cases (b : Behaviour Value) :
    b ∈ V1.Execution.behavioursOf src (NoStart.initial (prepared hk schedule)) ↔
      ((∃ t, Outcome R schedule (store hk schedule) t .trap) ∧ b = .traps) ∨
      ((∃ t, Outcome R schedule (store hk schedule) t (.values [])) ∧ b = .returns []) ∨
      (ImportFamilyDivergence.ReachedD R D hk schedule ∧ b = .diverges) :=
  Proofs.native_behaviour_cases ha hlc hD hs hd hln hl hc b

theorem observation_iff (b : Behaviour Value) :
    b ∈ V1.Execution.behavioursOf src (NoStart.initial (prepared hk schedule)) ↔
      Behaviour.map Value.toCore b ∈ Silmaril.Wasm.Execution.Core.behavioursOf .spec host (entry hk schedule) :=
  Proofs.observation_iff ha hlc hD hs hd hln hl hc b

theorem observations :
    Behaviour.mapSet Value.toCore (V1.Execution.behavioursOf src (NoStart.initial (prepared hk schedule))) =
      Silmaril.Wasm.Execution.Core.behavioursOf .spec host (entry hk schedule) :=
  Proofs.observations ha hlc hD hs hd hln hl hc

theorem instantiated_observations {c : Silmaril.Wasm.Execution.Core.Config (Fin k)}
    (hi : Silmaril.Wasm.Execution.Core.Instantiate .spec host ((input k).mapCode V1.Func.toLime).toCore
      (source hk schedule) (coreSupplied k) c) :
    Behaviour.mapSet Value.toCore (V1.Execution.behavioursOf src (NoStart.initial (prepared hk schedule))) =
      Silmaril.Wasm.Execution.Core.behavioursOf .spec host c :=
  Proofs.instantiated_observations ha hlc hD hs hd hln hl hc hi

end
section
open ImportFamily ImportFamilyTransport ImportFamilyDivergence Silmaril.Wasm.Execution.Runtime
variable {k : Nat}


theorem runtime_returned_iff {Code : Type} (reply : Fin k → Nat → NativeResult) (D : Fin k → Nat → Prop)
    (i : Fin k) (s t : Silmaril.Wasm.Execution.Runtime.Store Code (Fin k)) (args : List Value) (r : NativeResult) :
    runtimeDHost reply D i s args (.returned t r) ↔ runtimeHost reply i s args (.returned t r) :=
  Proofs.runtime_returned_iff reply D i s t args r

theorem model_history_pure (reply : Fin k → Nat → NativeResult) (D : Fin k → Nat → Prop)
    {hk : Bound k} {schedule remaining : List (Fin k)} {p : Values} {s : NativeStore k}
    (h : NativeHistory (runtimeDHost reply D) hk schedule remaining p s) : NativeHistory (runtimeHost reply) hk schedule remaining p s :=
  Proofs.model_history_pure reply D h

theorem model_history_embed (reply : Fin k → Nat → NativeResult) (D : Fin k → Nat → Prop)
    {hk : Bound k} {schedule remaining : List (Fin k)} {p : Values} {s : NativeStore k}
    (h : NativeHistory (runtimeHost reply) hk schedule remaining p s) : NativeHistory (runtimeDHost reply D) hk schedule remaining p s :=
  Proofs.model_history_embed reply D h

theorem model_lookup (reply : Fin k → Nat → NativeResult) (D : Fin k → Nat → Prop) (hk : Bound k) (schedule : List (Fin k)) :
    NativeLookup (runtimeDHost reply D) hk schedule :=
  Proofs.model_lookup reply D hk schedule

theorem runtime_compatible (reply : Fin k → Nat → NativeResult) (D : Fin k → Nat → Prop) :
    HostSemantics.Compatible V1.Func.toLime (runtimeDHost reply D) (runtimeDHost reply D) :=
  Proofs.runtime_compatible reply D

theorem core_compatible (reply : Fin k → Nat → NativeResult) (D : Fin k → Nat → Prop) :
    Silmaril.Wasm.Lime1.Execution.HostCompatible (runtimeDHost reply D) (updatingDHost reply D) :=
  Proofs.core_compatible reply D

theorem model_reply_lift (reply : Fin k → Nat → NativeResult) (D : Fin k → Nat → Prop) (hk : Bound k) (schedule : List (Fin k)) :
    ReplyLift (runtimeDHost reply D) (updatingReplies reply) hk schedule :=
  Proofs.model_reply_lift reply D hk schedule

theorem model_D_lift (reply : Fin k → Nat → NativeResult) (D : Fin k → Nat → Prop) (hk : Bound k) (schedule : List (Fin k)) :
    DLift (runtimeDHost reply D) (updatingReplies reply) (fun i s => D i s.globals.length) hk schedule :=
  Proofs.model_D_lift reply D hk schedule

theorem model_divergence_iff (reply : Fin k → Nat → NativeResult) (D : Fin k → Nat → Prop) (hk : Bound k) (schedule : List (Fin k)) :
    V1.Execution.InstantiationDiverges (runtimeDHost reply D) (input k) (sourceModule hk schedule) (supplied k) ↔
      ReachedD (updatingReplies reply) (fun i s => D i s.globals.length) hk schedule :=
  Proofs.model_divergence_iff reply D hk schedule

theorem model_observations (reply : Fin k → Nat → NativeResult) (D : Fin k → Nat → Prop) (hk : Bound k) (schedule : List (Fin k)) :
    Behaviour.mapSet Value.toCore (V1.Execution.behavioursOf (runtimeDHost reply D) (NoStart.initial (prepared hk schedule))) =
      Silmaril.Wasm.Execution.Core.behavioursOf .spec (updatingDHost reply D) (entry hk schedule) :=
  Proofs.model_observations reply D hk schedule

theorem model_native_cases (reply : Fin k → Nat → NativeResult) (D : Fin k → Nat → Prop) (hk : Bound k) (schedule : List (Fin k)) (b : Behaviour Value) :
    b ∈ V1.Execution.behavioursOf (runtimeDHost reply D) (NoStart.initial (prepared hk schedule)) ↔
      ((∃ t, Outcome (updatingReplies reply) schedule (store hk schedule) t .trap) ∧ b = .traps) ∨
      ((∃ t, Outcome (updatingReplies reply) schedule (store hk schedule) t (.values [])) ∧ b = .returns []) ∨
      (ReachedD (updatingReplies reply) (fun i s => D i s.globals.length) hk schedule ∧ b = .diverges) :=
  Proofs.model_native_cases reply D hk schedule b

end
section
open ImportFamily ImportFamilyTransport ImportFamilyFinite ImportFamilyDivergence
open Silmaril.Wasm.Execution.Runtime


theorem native_middle_history (D : Fin 3 → Nat → Prop) :
    NativeHistory (runtimeDHost wordReply D) threeBound mixed [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] nativeFirst :=
  Proofs.native_middle_history D

theorem native_middle_pending (D : Fin 3 → Nat → Prop) :
    V1.Execution.Steps (runtimeDHost wordReply D) (NoStart.initial (prepared threeBound mixed))
      (nativeParked threeBound ⟨2, by decide⟩ [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] nativeFirst) :=
  Proofs.native_middle_pending D

theorem native_middle_store_and_D : nativeFirst.globals = [global (⟨0, by decide⟩ : Fin 3)] ∧
    runtimeDHost wordReply atTwoOne (⟨2, by decide⟩ : Fin 3) nativeFirst [] .diverged :=
  Proofs.native_middle_store_and_D

theorem native_middle_infinite_suffix :
    V1.Execution.Diverges (runtimeDHost wordReply atTwoOne)
      (nativeParked threeBound ⟨2, by decide⟩ [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] nativeFirst) :=
  Proofs.native_middle_infinite_suffix

theorem native_middle_divergence :
    V1.Execution.InstantiationDiverges (runtimeDHost wordReply atTwoOne) (input 3) (sourceModule threeBound mixed) (supplied 3) :=
  Proofs.native_middle_divergence

theorem chosen_reply_then_D {ns : NativeStore 3}
    (hn : NativeHistory (runtimeDHost wordReply atOneTwo) threeBound mixed [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] ns)
    (hrel : StoreRel ns mixedFirst) :
    ∃ nt, runtimeDHost wordReply atOneTwo (⟨2, by decide⟩ : Fin 3) ns [] (.returned nt (.values [.int .i32 201])) ∧
      NativeHistory (runtimeDHost wordReply atOneTwo) threeBound mixed [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0, .int .i32 201] nt ∧
      StoreRel nt mixedSecond ∧ runtimeDHost wordReply atOneTwo (⟨1, by decide⟩ : Fin 3) nt [] .diverged :=
  Proofs.chosen_reply_then_D hn hrel

theorem chosen_reply_then_D_inhabited :
    ∃ ns nt, NativeHistory (runtimeDHost wordReply atOneTwo) threeBound mixed [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] ns ∧
      StoreRel ns mixedFirst ∧ runtimeDHost wordReply atOneTwo (⟨2, by decide⟩ : Fin 3) ns [] (.returned nt (.values [.int .i32 201])) ∧
      NativeHistory (runtimeDHost wordReply atOneTwo) threeBound mixed [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0, .int .i32 201] nt ∧
      StoreRel nt mixedSecond ∧ runtimeDHost wordReply atOneTwo (⟨1, by decide⟩ : Fin 3) nt [] .diverged :=
  Proofs.chosen_reply_then_D_inhabited

theorem empty_observation_iff {k : Nat} (D : Fin k → Nat → Prop) (hk : Bound k) (schedule : List (Fin k)) (b : Behaviour Value) :
    b ∈ V1.Execution.behavioursOf (runtimeDHost emptyReply D) (NoStart.initial (prepared hk schedule)) ↔
      b = .returns [] ∨ (b = .diverges ∧ ReachedD (updatingReplies emptyReply) (fun i s => D i s.globals.length) hk schedule) :=
  Proofs.empty_observation_iff D hk schedule b

theorem mixed_success_and_D :
    (∃ nt, V1.Execution.Instantiation (runtimeDHost emptyReply atTwoOne) (input 3) (sourceModule threeBound mixed) (supplied 3) nt (moduleInstance 3) (.values [])) ∧
    V1.Execution.InstantiationDiverges (runtimeDHost emptyReply atTwoOne) (input 3) (sourceModule threeBound mixed) (supplied 3) :=
  Proofs.mixed_success_and_D

theorem mixed_success_D_observations :
    V1.Execution.behavioursOf (runtimeDHost emptyReply atTwoOne) (NoStart.initial (prepared threeBound mixed)) = {.returns [], .diverges} :=
  Proofs.mixed_success_D_observations

theorem singleton_native_divergence {k : Nat} (reply : Fin k → Nat → NativeResult) (D : Fin k → Nat → Prop)
    (hk : Bound k) (i : Fin k) (hd : D i 0) :
    V1.Execution.InstantiationDiverges (runtimeDHost reply D) (input k) (sourceModule hk [i]) (supplied k) :=
  Proofs.singleton_native_divergence reply D hk i hd

theorem empty_no_native_divergence {k : Nat} (reply : Fin k → Nat → NativeResult) (D : Fin k → Nat → Prop) (hk : Bound k) :
    ¬ V1.Execution.InstantiationDiverges (runtimeDHost reply D) (input k) (sourceModule hk []) (supplied k) :=
  Proofs.empty_no_native_divergence reply D hk

theorem empty_native_observations {k : Nat} (D : Fin k → Nat → Prop) (hk : Bound k) :
    V1.Execution.behavioursOf (runtimeDHost emptyReply D) (NoStart.initial (prepared hk [])) = {.returns []} :=
  Proofs.empty_native_observations D hk

end
section
open ImportFamily ImportFamilyTransport ImportFamilyFinite ImportFamilyDivergence
open Silmaril.Wasm.Execution.Runtime


theorem wrong_token_enabled_native :
    runtimeDHost wordReply atOneOne (⟨1, by decide⟩ : Fin 3) nativeFirst [] .diverged ∧
    ¬ runtimeDHost wordReply atOneOne (⟨2, by decide⟩ : Fin 3) nativeFirst [] .diverged :=
  Proofs.wrong_token_enabled_native

theorem wrong_other_local_step :
    V1.Execution.Step (runtimeDHost wordReply atOneOne)
      (nativeParked threeBound ⟨1, by decide⟩ [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] nativeFirst)
      (nativeParked threeBound ⟨1, by decide⟩ [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] nativeFirst) :=
  Proofs.wrong_other_local_step

theorem wrong_token_no_native_divergence :
    ¬ V1.Execution.InstantiationDiverges (runtimeDHost wordReply atOneOne) (input 3) (sourceModule threeBound mixed) (supplied 3) :=
  Proofs.wrong_token_no_native_divergence

theorem word_no_supported_outcome {k : Nat} (hk : Bound k) (schedule : List (Fin k)) (hne : schedule ≠ [])
    {t : Silmaril.Wasm.Execution.Core.Store (Fin k)} {r : NativeResult}
    (ho : Outcome (updatingReplies wordReply) schedule (store hk schedule) t r) (hv : CallerStart.VoidResult r) : False :=
  Proofs.word_no_supported_outcome hk schedule hne ho hv

theorem wrong_token_observations :
    V1.Execution.behavioursOf (runtimeDHost wordReply atOneOne) (NoStart.initial (prepared threeBound mixed)) = ∅ :=
  Proofs.wrong_token_observations

theorem final_no_native_divergence {k : Nat} (reply : Fin k → Nat → NativeResult) (hk : Bound k) (schedule : List (Fin k)) :
    ¬ V1.Execution.InstantiationDiverges (runtimeDHost reply (finalOnly schedule)) (input k) (sourceModule hk schedule) (supplied k) :=
  Proofs.final_no_native_divergence reply hk schedule

theorem final_native_observations {k : Nat} (hk : Bound k) (schedule : List (Fin k)) :
    V1.Execution.behavioursOf (runtimeDHost emptyReply (finalOnly schedule)) (NoStart.initial (prepared hk schedule)) = {.returns []} :=
  Proofs.final_native_observations hk schedule

theorem final_inhabited_native :
    NativeHistory (runtimeDHost emptyReply (finalOnly mixed)) threeBound mixed [] [] nativeFinal ∧
    V1.Execution.Instantiation (runtimeDHost emptyReply (finalOnly mixed)) (input 3) (sourceModule threeBound mixed) (supplied 3) nativeFinal (moduleInstance 3) (.values []) ∧
    runtimeDHost emptyReply (finalOnly mixed) (⟨1, by decide⟩ : Fin 3) nativeFinal [] .diverged :=
  Proofs.final_inhabited_native

theorem post_trap_no_native_divergence :
    ¬ V1.Execution.InstantiationDiverges (runtimeDHost thirdTrapReply postTrapOnly) (input 3) (sourceModule threeBound mixed) (supplied 3) :=
  Proofs.post_trap_no_native_divergence

theorem post_trap_inhabited_native :
    V1.Execution.Instantiation (runtimeDHost thirdTrapReply postTrapOnly) (input 3) (sourceModule threeBound mixed) (supplied 3) nativeTrap (moduleInstance 3) .trap ∧
    runtimeDHost thirdTrapReply postTrapOnly (⟨0, by decide⟩ : Fin 3) nativeTrap [] .diverged :=
  Proofs.post_trap_inhabited_native

theorem post_trap_no_values_outcome : ¬ ∃ t, Outcome (updatingReplies thirdTrapReply) mixed (store threeBound mixed) t (.values []) :=
  Proofs.post_trap_no_values_outcome

theorem post_trap_native_observations :
    V1.Execution.behavioursOf (runtimeDHost thirdTrapReply postTrapOnly) (NoStart.initial (prepared threeBound mixed)) = {.traps} :=
  Proofs.post_trap_native_observations

end
section
open ImportFamily ImportFamilyTransport ImportFamilyFinite ImportFamilyDivergence
open Silmaril.Wasm.Execution.Runtime
variable {k : Nat}


theorem absent_native_lookup (hk : Bound k) (schedule : List (Fin k)) : NativeLookup absentRuntime hk schedule :=
  Proofs.absent_native_lookup hk schedule

theorem absent_runtime_compatible : HostSemantics.Compatible V1.Func.toLime
    (absentRuntime (k := k)) absentRuntime :=
  Proofs.absent_runtime_compatible

theorem absent_core_compatible : Silmaril.Wasm.Lime1.Execution.HostCompatible
    (absentRuntime (k := k)) (absentHost k) :=
  Proofs.absent_core_compatible

theorem absent_native_pending (hk : Bound k) (i : Fin k) :
    V1.Execution.Steps absentRuntime (NoStart.initial (prepared hk [i])) (nativeParked hk i [] [] (prepared hk [i]).store) :=
  Proofs.absent_native_pending hk i

theorem absent_no_native_divergence (hk : Bound k) (schedule : List (Fin k)) :
    ¬ V1.Execution.InstantiationDiverges absentRuntime (input k) (sourceModule hk schedule) (supplied k) :=
  Proofs.absent_no_native_divergence hk schedule

theorem absent_native_observations (hk : Bound k) (schedule : List (Fin k)) (hne : schedule ≠ []) :
    V1.Execution.behavioursOf absentRuntime (NoStart.initial (prepared hk schedule)) = ∅ :=
  Proofs.absent_native_observations hk schedule hne

end
section
open ImportFamily ImportFamilyTransport ImportFamilyDivergence Silmaril.Wasm.Execution.Runtime
variable {k : Nat}

/-- Unilateral matching permits target-only D, independently of returned lifting. -/

theorem finite_core_compatible (reply : Fin k → Nat → NativeResult) (D : Fin k → Nat → Prop) :
    Silmaril.Wasm.Lime1.Execution.HostCompatible (runtimeHost reply) (updatingDHost reply D) :=
  Proofs.finite_core_compatible reply D

theorem independence_actual_site :
    NativeHistory (runtimeHost wordReply) threeBound mixed [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] nativeFirst ∧
    StoreRel nativeFirst mixedFirst ∧
    V1.Execution.Steps (runtimeHost wordReply) (NoStart.initial (prepared threeBound mixed))
      (nativeParked threeBound ⟨2, by decide⟩ [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] nativeFirst) :=
  Proofs.independence_actual_site

theorem no_D_lift : ¬ DLift (runtimeHost wordReply) (updatingReplies wordReply)
    (fun i s => atTwoOne i s.globals.length) threeBound mixed :=
  Proofs.no_D_lift

theorem forward_reply_not_D_lift :
    HostSemantics.Compatible V1.Func.toLime (runtimeHost (wordReply : Fin 3 → Nat → NativeResult)) (runtimeHost wordReply) ∧
    Silmaril.Wasm.Lime1.Execution.HostCompatible (runtimeHost (wordReply : Fin 3 → Nat → NativeResult)) (updatingDHost wordReply atTwoOne) ∧
    ReplyLift (runtimeHost wordReply) (updatingReplies wordReply) threeBound mixed ∧
    NativeLookup (runtimeHost wordReply) threeBound mixed ∧ Lookup (updatingReplies wordReply) threeBound mixed ∧
    ¬ DLift (runtimeHost wordReply) (updatingReplies wordReply) (fun i s => atTwoOne i s.globals.length) threeBound mixed :=
  Proofs.forward_reply_not_D_lift

theorem finite_source_no_native_divergence (reply : Fin k → Nat → NativeResult) (hk : Bound k) (schedule : List (Fin k)) :
    ¬ V1.Execution.InstantiationDiverges (runtimeHost reply) (input k) (sourceModule hk schedule) (supplied k) :=
  Proofs.finite_source_no_native_divergence reply hk schedule

theorem independence_divergence_gap :
    Silmaril.Wasm.Execution.Core.Diverges .spec (updatingDHost wordReply atTwoOne) (entry threeBound mixed) ∧
    ¬ V1.Execution.InstantiationDiverges (runtimeHost wordReply) (input 3) (sourceModule threeBound mixed) (supplied 3) :=
  Proofs.independence_divergence_gap

end
end Silmaril.Wasm.V1.SOS.ImportFamilyNativeDivergence
