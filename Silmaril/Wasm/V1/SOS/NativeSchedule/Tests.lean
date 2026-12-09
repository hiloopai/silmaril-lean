module
public import Silmaril.Wasm.V1.SOS.NativeSchedule.Thms
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.NativeSchedule
open Silmaril.Wasm.Execution.Runtime Silmaril.Wasm.V1.Execution

-- Same actual two-import family. Metadata does NOT equal the older one-host/start1 store.
example (schedule : List Bool) : prepare? CallSchedule.input (CallSchedule.sourceModule schedule) [.func ⟨0⟩, .func ⟨1⟩] = some (CallSchedule.prepared schedule) := CallSchedule.prepare_exact schedule
example : CallSchedule.function [] = NopFamily.function 0 := rfl
example : CallSchedule.function [false] = CallerStart.function := rfl
example : frame.module.funcs = [⟨0⟩, ⟨1⟩, ⟨2⟩] := rfl
example (host : NativeHost) : Instantiation host CallSchedule.input (CallSchedule.sourceModule []) [.func ⟨0⟩, .func ⟨1⟩]
    (CallSchedule.prepared []).store (CallSchedule.prepared []).module (.values []) := zero_instantiation host
example : Instantiation (runtimeHost emptyReply) CallSchedule.input (CallSchedule.sourceModule [true]) [.func ⟨0⟩, .func ⟨1⟩]
    (bump true (CallSchedule.prepared [true]).store) (CallSchedule.prepared [true]).module (.values []) := count_instantiation [true]
example : Instantiation (runtimeHost emptyReply) CallSchedule.input (CallSchedule.sourceModule CallSchedule.mixed) [.func ⟨0⟩, .func ⟨1⟩]
    (bump false (bump true (bump false (CallSchedule.prepared CallSchedule.mixed).store)))
    (CallSchedule.prepared CallSchedule.mixed).module (.values []) := count_instantiation CallSchedule.mixed
example : (CallSchedule.mixed.foldl (fun s b => bump b s) (CallSchedule.prepared CallSchedule.mixed).store).globals =
    [global false, global true, global false] := count_globals CallSchedule.mixed

-- Native host1 sees the first post-store, empty arguments, retained prefix7; returns101.
example : Steps (runtimeHost wordReply) (NoStart.initial (CallSchedule.prepared CallSchedule.mixed))
    (wrap (bump false (CallSchedule.prepared CallSchedule.mixed).store)
      (values [.int .i32 7] ++ .invoke (address true) :: calls [false])) := mixed_second_seen
example : (bump false (CallSchedule.prepared CallSchedule.mixed).store).globals = [global false] ∧
    runtimeHost wordReply true (bump false (CallSchedule.prepared CallSchedule.mixed).store) []
      (.returned (bump true (bump false (CallSchedule.prepared CallSchedule.mixed).store)) (.values [.int .i32 101])) := mixed_second_reply
example : Steps (runtimeHost wordReply) (NoStart.initial (CallSchedule.prepared CallSchedule.mixed))
    (resultFrame (bump false (bump true (bump false (CallSchedule.prepared CallSchedule.mixed).store)))
      (.values [.int .i32 7, .int .i32 101, .int .i32 9])) := mixed_word_frame
example (t : NativeStore) (m : ModuleInst) (r : NativeResult) :
    ¬ Instantiation (runtimeHost wordReply) CallSchedule.input (CallSchedule.sourceModule CallSchedule.mixed) [.func ⟨0⟩, .func ⟨1⟩] t m r :=
  word_no_instantiation CallSchedule.mixed (by decide) t m r

-- Actual second trap clears7, skips final0 and finishes at the native [9,17] store.
example : Instantiation (runtimeHost rightTrapReply) CallSchedule.input (CallSchedule.sourceModule CallSchedule.mixed) [.func ⟨0⟩, .func ⟨1⟩]
    (bump true (bump false (CallSchedule.prepared CallSchedule.mixed).store)) (CallSchedule.prepared CallSchedule.mixed).module .trap := mixed_trap_instantiation
example : (bump true (bump false (CallSchedule.prepared CallSchedule.mixed).store)).globals = [global false, global true] := rfl

-- Arbitrary-tail empty-later reply retains earlier values, callee is actual import1.
example (host : NativeHost) (s t : NativeStore) (tail : List Admin)
    (hf : s.funcs[1]? = some (.host ⟨[], []⟩ true)) (hh : host true s [] (.returned t (.values []))) :
    Steps host (wrap s (values [.int .i32 7] ++ .source (.call ⟨1⟩) :: tail))
      (wrap t (values [.int .i32 7] ++ tail)) := continuation_values true s t _ [] tail hf hh

-- Strong adapter contracts and WF/frontier obligations are distinct from local lookup.
example (reply : Bool → Nat → NativeResult) :
    HostSemantics.Compatible V1.Func.toLime (runtimeHost reply) (runtimeHost reply) ∧
    Silmaril.Wasm.Lime1.Execution.HostCompatible (runtimeHost reply) (coreHost reply) :=
  ⟨runtime_compatible reply, core_compatible reply⟩
example (b : Bool) (s : Silmaril.Wasm.Lime1.Execution.Store Bool) (h : Silmaril.Wasm.Lime1.Execution.StoreWF s) :
    Silmaril.Wasm.Lime1.Execution.StoreWF (bump b s) ∧ Silmaril.Wasm.Lime1.Execution.StoreExt s (bump b s) :=
  ⟨bump_wf b s h, bump_frontier b s⟩

-- Start from an arbitrary ALREADY chosen native first endpoint; the third lift uses produced nt.
example (ns : NativeStore)
    (hn : History (runtimeHost wordReply) CallSchedule.mixed [true, false] [.int .i32 7] ns)
    (hr : StoreRel ns (CallSchedule.bump false (CallSchedule.store CallSchedule.mixed))) :
    ∃ nt nu, runtimeHost wordReply true ns [] (.returned nt (.values [.int .i32 101])) ∧
      runtimeHost wordReply false nt [] (.returned nu (.values [.int .i32 9])) ∧
      StoreRel nu (CallSchedule.bump false (CallSchedule.bump true (CallSchedule.bump false (CallSchedule.store CallSchedule.mixed)))) := by
  obtain ⟨nt, nu, ht, _, _, hu, _, hs⟩ := mixed_chosen_lifts ns hn hr
  exact ⟨nt, nu, ht, hu, hs⟩
example : History (runtimeHost wordReply) CallSchedule.mixed [true, false] [.int .i32 7]
    (bump false (CallSchedule.prepared CallSchedule.mixed).store) := .values .initial ⟨rfl, rfl⟩

-- Concrete finite erased-projection reflection, not raw final-store equality.
example (reply : Bool → Nat → NativeResult) (schedule : List Bool)
    (P : Silmaril.Wasm.Execution.Core.Store Bool → Prop) (r : NativeResult) :
    (∃ nt, Instantiation (runtimeHost reply) CallSchedule.input (CallSchedule.sourceModule schedule) [.func ⟨0⟩, .func ⟨1⟩]
      nt (CallSchedule.prepared schedule).module r ∧ P ((nt.mapCode V1.Func.toLime).toCore)) ↔
    ∃ ct, CallSchedule.Outcome (coreReplies reply) schedule ct r ∧ CallerStart.VoidResult r ∧
      P (Silmaril.Wasm.Lime1.Execution.ToCore.Store.erase ct) := runtime_projected_iff reply schedule P r

-- An actual native raw trace travels BOTH adapters to an admitted RELATED endpoint,
-- not an asserted raw-equal chosen canonical Core endpoint.
example : ∃ d, Silmaril.Wasm.Execution.Core.Instantiate .spec (coreHost wordReply) (CallSchedule.input.mapCode V1.Func.toLime).toCore
      (CallSchedule.source CallSchedule.mixed) [.func 0, .func 1] (CallSchedule.entry CallSchedule.mixed) ∧
    Silmaril.Wasm.Execution.Core.Steps .spec (coreHost wordReply) (CallSchedule.entry CallSchedule.mixed) d ∧
    Transport.CoreRelated (resultFrame (bump false (bump true (bump false (CallSchedule.prepared CallSchedule.mixed).store)))
      (.values [.int .i32 7, .int .i32 101, .int .i32 9])) d := transported_mixed_word

-- Target extra replies show why BOTH unilateral contracts + lookups cannot supply ReplyLift.
example : ¬ ReplyLift (fun _ _ _ _ => False) (coreReplies emptyReply) [false] := forward_not_reply_lift.2.2.2.2
end Silmaril.Wasm.V1.SOS.NativeSchedule

#print axioms Silmaril.Wasm.V1.SOS.NativeSchedule.module_lookup
#print axioms Silmaril.Wasm.V1.SOS.NativeSchedule.call_step
#print axioms Silmaril.Wasm.V1.SOS.NativeSchedule.host_return
#print axioms Silmaril.Wasm.V1.SOS.NativeSchedule.continuation_values
#print axioms Silmaril.Wasm.V1.SOS.NativeSchedule.clear_trap
#print axioms Silmaril.Wasm.V1.SOS.NativeSchedule.continuation_trap
#print axioms Silmaril.Wasm.V1.SOS.NativeSchedule.segment_trans
#print axioms Silmaril.Wasm.V1.SOS.NativeSchedule.segment_suffix
#print axioms Silmaril.Wasm.V1.SOS.NativeSchedule.lookup_of_after
#print axioms Silmaril.Wasm.V1.SOS.NativeSchedule.segment_continuation
#print axioms Silmaril.Wasm.V1.SOS.NativeSchedule.initial_body
#print axioms Silmaril.Wasm.V1.SOS.NativeSchedule.history_reached
#print axioms Silmaril.Wasm.V1.SOS.NativeSchedule.outcome_frame
#print axioms Silmaril.Wasm.V1.SOS.NativeSchedule.instantiate_of_outcome
#print axioms Silmaril.Wasm.V1.SOS.NativeSchedule.runtime_history_funcs
#print axioms Silmaril.Wasm.V1.SOS.NativeSchedule.runtime_lookup
#print axioms Silmaril.Wasm.V1.SOS.NativeSchedule.lookup_zero
#print axioms Silmaril.Wasm.V1.SOS.NativeSchedule.zero_instantiation
#print axioms Silmaril.Wasm.V1.SOS.NativeSchedule.count_segment
#print axioms Silmaril.Wasm.V1.SOS.NativeSchedule.count_history
#print axioms Silmaril.Wasm.V1.SOS.NativeSchedule.count_instantiation
#print axioms Silmaril.Wasm.V1.SOS.NativeSchedule.count_globals
#print axioms Silmaril.Wasm.V1.SOS.NativeSchedule.mixed_word_history
#print axioms Silmaril.Wasm.V1.SOS.NativeSchedule.mixed_second_seen
#print axioms Silmaril.Wasm.V1.SOS.NativeSchedule.mixed_second_reply
#print axioms Silmaril.Wasm.V1.SOS.NativeSchedule.mixed_word_frame
#print axioms Silmaril.Wasm.V1.SOS.NativeSchedule.mixed_trap_instantiation
#print axioms Silmaril.Wasm.V1.SOS.NativeSchedule.initial_related
#print axioms Silmaril.Wasm.V1.SOS.NativeSchedule.history_lift
#print axioms Silmaril.Wasm.V1.SOS.NativeSchedule.outcome_lift
#print axioms Silmaril.Wasm.V1.SOS.NativeSchedule.native_of_core_outcome
#print axioms Silmaril.Wasm.V1.SOS.NativeSchedule.transported_finish
#print axioms Silmaril.Wasm.V1.SOS.NativeSchedule.projected_instantiation_iff
#print axioms Silmaril.Wasm.V1.SOS.NativeSchedule.module_exact
#print axioms Silmaril.Wasm.V1.SOS.NativeSchedule.finite_iff
#print axioms Silmaril.Wasm.V1.SOS.NativeSchedule.projected_finish
#print axioms Silmaril.Wasm.V1.SOS.NativeSchedule.bump_wf
#print axioms Silmaril.Wasm.V1.SOS.NativeSchedule.bump_frontier
#print axioms Silmaril.Wasm.V1.SOS.NativeSchedule.erase_bump
#print axioms Silmaril.Wasm.V1.SOS.NativeSchedule.bump_square
#print axioms Silmaril.Wasm.V1.SOS.NativeSchedule.related_length
#print axioms Silmaril.Wasm.V1.SOS.NativeSchedule.related_bump
#print axioms Silmaril.Wasm.V1.SOS.NativeSchedule.runtime_compatible
#print axioms Silmaril.Wasm.V1.SOS.NativeSchedule.core_compatible
#print axioms Silmaril.Wasm.V1.SOS.NativeSchedule.runtime_reply_lift
#print axioms Silmaril.Wasm.V1.SOS.NativeSchedule.runtime_projected_iff
#print axioms Silmaril.Wasm.V1.SOS.NativeSchedule.allocated_wf
#print axioms Silmaril.Wasm.V1.SOS.NativeSchedule.initial_core_related
#print axioms Silmaril.Wasm.V1.SOS.NativeSchedule.transported_steps
#print axioms Silmaril.Wasm.V1.SOS.NativeSchedule.transported_history
#print axioms Silmaril.Wasm.V1.SOS.NativeSchedule.word_no_instantiation
#print axioms Silmaril.Wasm.V1.SOS.NativeSchedule.transported_mixed_word
#print axioms Silmaril.Wasm.V1.SOS.NativeSchedule.transported_mixed_trap
#print axioms Silmaril.Wasm.V1.SOS.NativeSchedule.mixed_chosen_lifts
#print axioms Silmaril.Wasm.V1.SOS.NativeSchedule.forward_not_reply_lift
