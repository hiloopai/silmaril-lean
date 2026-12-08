module
public import Silmaril.Wasm.V1.SOS.NativeSchedule.Defs
import Silmaril.Proofs.Wasm.V1.SOS.NativeSchedule
import Silmaril.Proofs.Wasm.V1.SOS.NativeScheduleModel
import Silmaril.Proofs.Wasm.V1.SOS.NativeScheduleBridge
import Silmaril.Proofs.Wasm.V1.SOS.NativeScheduleInstances
import Silmaril.Proofs.Wasm.V1.SOS.NativeScheduleTransport
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.NativeSchedule.Proofs
open Silmaril.Wasm.Execution.Runtime Silmaril.Wasm.V1.Execution

theorem word_no_instantiation (schedule : List Bool) (hne : schedule ≠ []) (t : NativeStore) (m : ModuleInst) (r : NativeResult) :
    ¬ Instantiation (runtimeHost wordReply) CallSchedule.input (CallSchedule.sourceModule schedule) [.func ⟨0⟩, .func ⟨1⟩] t m r := by
  intro h
  have hm := module_exact h
  subst m
  obtain ⟨d, hf, _⟩ := transported_finish (runtime_compatible wordReply) (core_compatible wordReply) h
  exact CallSchedule.word_no_finish schedule hne d r.toCore hf

theorem transported_mixed_word : ∃ d,
    Silmaril.Wasm.Execution.Core.Instantiate .spec (coreHost wordReply) (CallSchedule.input.mapCode V1.Func.toLime).toCore
      (CallSchedule.source CallSchedule.mixed) [.func 0, .func 1] (CallSchedule.entry CallSchedule.mixed) ∧
    Silmaril.Wasm.Execution.Core.Steps .spec (coreHost wordReply) (CallSchedule.entry CallSchedule.mixed) d ∧
    Transport.CoreRelated (resultFrame (bump false (bump true (bump false (CallSchedule.prepared CallSchedule.mixed).store)))
      (.values [.int .i32 7, .int .i32 101, .int .i32 9])) d :=
  transported_steps (runtime_compatible wordReply) (core_compatible wordReply) mixed_word_frame

theorem transported_mixed_trap : ∃ d,
    Silmaril.Wasm.Execution.Core.Entry.Finishes .spec (coreHost rightTrapReply) (CallSchedule.entry CallSchedule.mixed) d .trap ∧
    StoreRel (bump true (bump false (CallSchedule.prepared CallSchedule.mixed).store)) d.store :=
  transported_finish (runtime_compatible rightTrapReply) (core_compatible rightTrapReply) mixed_trap_instantiation

/-- The second returned lift starts at the arbitrary already-chosen native first endpoint;
the third starts at THAT second lift's produced nt, not at a reset source store. -/
theorem mixed_chosen_lifts (ns : NativeStore)
    (hn : History (runtimeHost wordReply) CallSchedule.mixed [true, false] [.int .i32 7] ns)
    (hrel : StoreRel ns (CallSchedule.bump false (CallSchedule.store CallSchedule.mixed))) :
    ∃ nt nu, runtimeHost wordReply true ns [] (.returned nt (.values [.int .i32 101])) ∧
      History (runtimeHost wordReply) CallSchedule.mixed [false] [.int .i32 7, .int .i32 101] nt ∧
      StoreRel nt (CallSchedule.bump true (CallSchedule.bump false (CallSchedule.store CallSchedule.mixed))) ∧
      runtimeHost wordReply false nt [] (.returned nu (.values [.int .i32 9])) ∧
      History (runtimeHost wordReply) CallSchedule.mixed [] [.int .i32 7, .int .i32 101, .int .i32 9] nu ∧
      StoreRel nu (CallSchedule.bump false (CallSchedule.bump true (CallSchedule.bump false (CallSchedule.store CallSchedule.mixed)))) := by
  have h₁ : CallSchedule.History (coreReplies wordReply) CallSchedule.mixed [true, false] [.int .i32 7]
      (CallSchedule.bump false (CallSchedule.store CallSchedule.mixed)) := .values .initial ⟨rfl, rfl⟩
  have h₂ : CallSchedule.History (coreReplies wordReply) CallSchedule.mixed [false] [.int .i32 7, .int .i32 101]
      (CallSchedule.bump true (CallSchedule.bump false (CallSchedule.store CallSchedule.mixed))) := .values h₁ ⟨rfl, rfl⟩
  obtain ⟨nt, ht, hr⟩ := runtime_reply_lift wordReply CallSchedule.mixed true [false] [.int .i32 7] _ h₁ ns hn hrel
    (.values [.int .i32 101]) _ ⟨rfl, rfl⟩
  have hn₂ : History (runtimeHost wordReply) CallSchedule.mixed [false] [.int .i32 7, .int .i32 101] nt := .values hn ht
  obtain ⟨nu, hu, hs⟩ := runtime_reply_lift wordReply CallSchedule.mixed false [] [.int .i32 7, .int .i32 101] _ h₂ nt hn₂ hr
    (.values [.int .i32 9]) _ ⟨rfl, rfl⟩
  exact ⟨nt, nu, ht, hn₂, hr, hu, .values hn₂ hu, hs⟩

/-- Both forward contracts and precise local lookups can hold while reverse lifting fails
at an inhabited actual initial host site. The target is allowed an extra returned reply. -/
theorem forward_not_reply_lift :
    HostSemantics.Compatible (H := Bool) V1.Func.toLime (fun _ _ _ _ => False) (fun _ _ _ _ => False) ∧
    Silmaril.Wasm.Lime1.Execution.HostCompatible (fun _ _ _ _ => False) (coreHost emptyReply) ∧
    Lookup (fun _ _ _ _ => False) [false] ∧
    CallSchedule.Lookup (coreReplies emptyReply) [false] ∧
    ¬ ReplyLift (fun _ _ _ _ => False) (coreReplies emptyReply) [false] := by
  refine ⟨?_, ?_, ?_, CallSchedule.updating_lookup (coreReply emptyReply) [false], ?_⟩
  · intro h s args out ho
    exact ho.elim
  · constructor
    · intro h s args t r ho hwf
      exact ho.elim
    · intro h s args out sc ho hs
      exact ho.elim
  · intro b remaining p s hp
    cases hp with
    | initial => rfl
    | values _ ho => exact ho.elim
  · intro hl
    have hc : CallSchedule.History (coreReplies emptyReply) [false] [false] [] (CallSchedule.store [false]) := .initial
    have hn : History (fun _ _ _ _ => False) [false] [false] [] (CallSchedule.prepared [false]).store := .initial
    obtain ⟨nt, ho, _⟩ := hl false [] [] _ hc _ hn (initial_related [false]) (.values []) _ ⟨rfl, rfl⟩
    exact ho
end Silmaril.Wasm.V1.SOS.NativeSchedule.Proofs
