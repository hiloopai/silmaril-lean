module
public import Silmaril.Wasm.V1.SOS.ImportFamilyTransport.Thms
import Silmaril.Wasm.V1.SOS.ImportFamilyTransport.Audit
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamilyTransport.Tests
open ImportFamily ImportFamilyFinite

-- All obligations discharged, genuinely instantiated changing-store void success, all k.
example {k : Nat} (hk : Bound k) (schedule : List (Fin k)) :
    ∃ nt, V1.Execution.Instantiation (runtimeHost emptyReply) (input k) (sourceModule hk schedule) (supplied k) nt (moduleInstance k) (.values []) ∧
      StoreRel nt (schedule.foldl (fun s i => bump i s) (store hk schedule)) :=
  native_of_core_outcome (runtime_reply_lift emptyReply hk schedule) (runtime_lookup emptyReply hk schedule) (.values (count_history hk schedule)) rfl

example : V1.Execution.Instantiation (runtimeHost emptyReply) (input 0) (sourceModule (by decide : Bound 0) []) (supplied 0)
    (prepared (by decide : Bound 0) []).store (moduleInstance 0) (.values []) := zero_native_instantiation _
example : ∃ nt, NativeOutcome (runtimeHost emptyReply) (by decide : Bound 1) [⟨0, by decide⟩] nt (.values []) ∧
    StoreRel nt (([⟨0, by decide⟩] : List (Fin 1)).foldl (fun s i => bump i s) (store (by decide : Bound 1) [⟨0, by decide⟩])) :=
  outcome_lift (runtime_reply_lift emptyReply _ _) (.values (count_history _ _))
example : ∃ nt, NativeOutcome (runtimeHost emptyReply) (by decide : Bound 2) [⟨1, by decide⟩, ⟨0, by decide⟩] nt (.values []) ∧
    StoreRel nt (([⟨1, by decide⟩, ⟨0, by decide⟩] : List (Fin 2)).foldl (fun s i => bump i s) (store (by decide : Bound 2) [⟨1, by decide⟩, ⟨0, by decide⟩])) :=
  outcome_lift (runtime_reply_lift emptyReply _ _) (.values (count_history _ _))

example (P : Silmaril.Wasm.Execution.Core.Store (Fin 3) → Prop) (r : NativeResult) :
    (∃ nt, V1.Execution.Instantiation (runtimeHost thirdTrapReply) (input 3) (sourceModule threeBound mixed) (supplied 3) nt (moduleInstance 3) r ∧
      P ((nt.mapCode V1.Func.toLime).toCore)) ↔
    ∃ ct, Outcome (updatingReplies thirdTrapReply) mixed (store threeBound mixed) ct r ∧ CallerStart.VoidResult r ∧
      P (Silmaril.Wasm.Lime1.Execution.ToCore.Store.erase ct) := runtime_projected_iff thirdTrapReply threeBound mixed P r

-- Chosen endpoint returned by the first history lift is used by the second return lift.
example : ∃ ns nt, NativeHistory (runtimeHost wordReply) threeBound mixed [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] ns ∧
    StoreRel ns mixedFirst ∧ runtimeHost wordReply (⟨2, by decide⟩ : Fin 3) ns [] (.returned nt (.values [.int .i32 201])) ∧
    NativeHistory (runtimeHost wordReply) threeBound mixed [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0, .int .i32 201] nt ∧ StoreRel nt mixedSecond := mixed_threaded_return
example {ns : NativeStore 3}
    (hn : NativeHistory (runtimeHost wordReply) threeBound mixed [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] ns)
    (hr : StoreRel ns mixedFirst) :
    ∃ nt, Segment (nativeReplies (runtimeHost wordReply)) [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] ns
      [⟨0, by decide⟩] [.int .i32 0, .int .i32 201, .int .i32 102] nt ∧ StoreRel nt mixedTrap := mixed_suffix_lift_from hn hr
example : ∃ nt, V1.Execution.Instantiation (runtimeHost thirdTrapReply) (input 3) (sourceModule threeBound mixed) (supplied 3) nt (moduleInstance 3) .trap ∧ StoreRel nt mixedTrap := mixed_trap_reflection
example : ∃ nt, V1.Execution.Instantiation (runtimeHost emptyReply) (input 3) (sourceModule threeBound mixed) (supplied 3) nt (moduleInstance 3) (.values []) ∧
    StoreRel nt (mixed.foldl (fun s i => bump i s) (store threeBound mixed)) := mixed_empty_reflection
example : ¬ ReplyLift (runtimeHost wordReply) (extraReplies 3) threeBound mixed := no_extra_reply_lift
example : Silmaril.Wasm.Execution.Core.Instantiate .spec extraHost ((input 3).mapCode V1.Func.toLime).toCore
    (source threeBound mixed) (coreSupplied 3) (entry threeBound mixed) := exists_entry threeBound mixed _

-- Every ACTUAL Core admitted successful run reconstructs an actual native Instantiation.
example : ∃ nt r, V1.Execution.Instantiation (runtimeHost emptyReply) (input 3) (sourceModule threeBound mixed) (supplied 3) nt (moduleInstance 3) r ∧
    StoreRel nt (mixed.foldl (fun s i => bump i s) (store threeBound mixed)) ∧
    (done (mixed.foldl (fun s i => bump i s) (store threeBound mixed)) (.values [])).frame = frame 3 ∧
    Silmaril.Wasm.Execution.Core.Result.values [] = r.toCore :=
  projected_finish (updating_adequate emptyReply threeBound mixed) (updating_lookup emptyReply threeBound mixed)
    (runtime_reply_lift emptyReply threeBound mixed) (runtime_lookup emptyReply threeBound mixed)
    (exists_entry threeBound mixed _) (count_finish threeBound mixed)
end Silmaril.Wasm.V1.SOS.ImportFamilyTransport.Tests
