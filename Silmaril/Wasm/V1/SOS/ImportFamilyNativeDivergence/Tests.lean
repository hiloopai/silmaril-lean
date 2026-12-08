module
public import Silmaril.Wasm.V1.SOS.ImportFamilyNativeDivergence.Thms
import Silmaril.Wasm.V1.SOS.ImportFamilyNativeDivergence.Audit
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamilyNativeDivergence.Tests
open ImportFamily ImportFamilyTransport ImportFamilyDivergence
open Silmaril.Wasm.Execution.Runtime

example : V1.Execution.behavioursOf (runtimeDHost emptyReply (fun _ _ => True))
    (NoStart.initial (prepared (by decide : Bound 0) [])) = {.returns []} := empty_native_observations _ _
example : ¬ V1.Execution.InstantiationDiverges (runtimeDHost (wordReply (k := 0)) (fun _ _ => True))
    (input 0) (sourceModule (by decide : Bound 0) []) (supplied 0) := empty_no_native_divergence _ _ _
example : V1.Execution.InstantiationDiverges (runtimeDHost (emptyReply (k := 1)) (fun _ _ => True))
    (input 1) (sourceModule (by decide : Bound 1) [⟨0, by decide⟩]) (supplied 1) := singleton_native_divergence _ _ _ _ trivial
example : V1.Execution.InstantiationDiverges (runtimeDHost (wordReply (k := 2)) (fun i _ => i.val = 1))
    (input 2) (sourceModule (by decide : Bound 2) [⟨1, by decide⟩]) (supplied 2) := singleton_native_divergence _ _ _ _ rfl

-- Genuine native prefix, preserved raw prefix[0], count1/store[10], scheduled token2.
example : V1.Execution.Steps (runtimeDHost wordReply atTwoOne) (NoStart.initial (prepared threeBound mixed))
    (nativeParked threeBound ⟨2, by decide⟩ [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] nativeFirst) := native_middle_pending _
example : V1.Execution.Diverges (runtimeDHost wordReply atTwoOne)
    (nativeParked threeBound ⟨2, by decide⟩ [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] nativeFirst) := native_middle_infinite_suffix
example : V1.Execution.InstantiationDiverges (runtimeDHost wordReply atTwoOne) (input 3) (sourceModule threeBound mixed) (supplied 3) := native_middle_divergence
example : V1.Execution.behavioursOf (runtimeDHost emptyReply atTwoOne) (NoStart.initial (prepared threeBound mixed)) = {.returns [], .diverges} := mixed_success_D_observations

-- Same reached store and prefix, but actual scheduled head2 has NO D. Other-token LOCAL step exists.
example : V1.Execution.Steps (runtimeDHost wordReply atOneOne) (NoStart.initial (prepared threeBound mixed))
    (nativeParked threeBound ⟨2, by decide⟩ [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] nativeFirst) := native_middle_pending _
example : runtimeDHost wordReply atOneOne (⟨1, by decide⟩ : Fin 3) nativeFirst [] .diverged ∧
    ¬ runtimeDHost wordReply atOneOne (⟨2, by decide⟩ : Fin 3) nativeFirst [] .diverged := wrong_token_enabled_native
example : V1.Execution.Step (runtimeDHost wordReply atOneOne)
    (nativeParked threeBound ⟨1, by decide⟩ [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] nativeFirst)
    (nativeParked threeBound ⟨1, by decide⟩ [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] nativeFirst) := wrong_other_local_step
example : V1.Execution.behavioursOf (runtimeDHost wordReply atOneOne) (NoStart.initial (prepared threeBound mixed)) = ∅ := wrong_token_observations
example : ¬ V1.Execution.InstantiationDiverges (runtimeDHost wordReply atOneOne) (input 3) (sourceModule threeBound mixed) (supplied 3) := wrong_token_no_native_divergence

-- Completed/post-trap D is ACTUALLY enabled at ACTUALLY reached stores, but no global divergence.
example : NativeHistory (runtimeDHost emptyReply (finalOnly mixed)) threeBound mixed [] [] nativeFinal ∧
    V1.Execution.Instantiation (runtimeDHost emptyReply (finalOnly mixed)) (input 3) (sourceModule threeBound mixed) (supplied 3) nativeFinal (moduleInstance 3) (.values []) ∧
    runtimeDHost emptyReply (finalOnly mixed) (⟨1, by decide⟩ : Fin 3) nativeFinal [] .diverged := final_inhabited_native
example : V1.Execution.behavioursOf (runtimeDHost emptyReply (finalOnly mixed)) (NoStart.initial (prepared threeBound mixed)) = {.returns []} := final_native_observations _ _
example : V1.Execution.Instantiation (runtimeDHost thirdTrapReply postTrapOnly) (input 3) (sourceModule threeBound mixed) (supplied 3) nativeTrap (moduleInstance 3) .trap ∧
    runtimeDHost thirdTrapReply postTrapOnly (⟨0, by decide⟩ : Fin 3) nativeTrap [] .diverged := post_trap_inhabited_native
example : V1.Execution.behavioursOf (runtimeDHost thirdTrapReply postTrapOnly) (NoStart.initial (prepared threeBound mixed)) = {.traps} := post_trap_native_observations

-- Separate D lift consumes the SAME produced return endpoint at noninitial next token1.
example : ∃ ns nt, NativeHistory (runtimeDHost wordReply atOneTwo) threeBound mixed [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] ns ∧
    StoreRel ns mixedFirst ∧ runtimeDHost wordReply atOneTwo (⟨2, by decide⟩ : Fin 3) ns [] (.returned nt (.values [.int .i32 201])) ∧
    NativeHistory (runtimeDHost wordReply atOneTwo) threeBound mixed [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0, .int .i32 201] nt ∧
    StoreRel nt mixedSecond ∧ runtimeDHost wordReply atOneTwo (⟨1, by decide⟩ : Fin 3) nt [] .diverged := chosen_reply_then_D_inhabited
example : ¬ DLift (runtimeHost wordReply) (updatingReplies wordReply) (fun i s => atTwoOne i s.globals.length) threeBound mixed := no_D_lift
example : Silmaril.Wasm.Execution.Core.Diverges .spec (updatingDHost wordReply atTwoOne) (entry threeBound mixed) ∧
    ¬ V1.Execution.InstantiationDiverges (runtimeHost wordReply) (input 3) (sourceModule threeBound mixed) (supplied 3) := independence_divergence_gap

example : V1.Execution.Steps absentRuntime (NoStart.initial (prepared (by decide : Bound 1) [⟨0, by decide⟩]))
    (nativeParked (by decide : Bound 1) ⟨0, by decide⟩ [] [] (prepared (by decide : Bound 1) [⟨0, by decide⟩]).store) := absent_native_pending _ _
example : V1.Execution.behavioursOf absentRuntime (NoStart.initial (prepared (by decide : Bound 1) [⟨0, by decide⟩])) = ∅ := absent_native_observations _ _ (by decide)

-- EXISTING observers; every actually admitted Core entry, not merely a stipulated canonical config.
example {c : Silmaril.Wasm.Execution.Core.Config (Fin 3)}
    (hi : Silmaril.Wasm.Execution.Core.Instantiate .spec (updatingDHost emptyReply atTwoOne) ((input 3).mapCode V1.Func.toLime).toCore
      (source threeBound mixed) (coreSupplied 3) c) :
    Behaviour.mapSet Value.toCore (V1.Execution.behavioursOf (runtimeDHost emptyReply atTwoOne) (NoStart.initial (prepared threeBound mixed))) =
      Silmaril.Wasm.Execution.Core.behavioursOf .spec (updatingDHost emptyReply atTwoOne) c :=
  instantiated_observations (updating_return_adequate emptyReply atTwoOne threeBound mixed) (updating_lookup emptyReply threeBound mixed)
    (updating_D_adequate emptyReply atTwoOne threeBound mixed) (model_reply_lift emptyReply atTwoOne threeBound mixed)
    (model_D_lift emptyReply atTwoOne threeBound mixed) (model_lookup emptyReply atTwoOne threeBound mixed)
    (runtime_compatible emptyReply atTwoOne) (core_compatible emptyReply atTwoOne) hi
end Silmaril.Wasm.V1.SOS.ImportFamilyNativeDivergence.Tests
