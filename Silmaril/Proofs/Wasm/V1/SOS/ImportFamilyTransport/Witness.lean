module
public import Silmaril.Wasm.V1.SOS.ImportFamilyTransport.Defs
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyTransport.Models
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyTransport.Lift
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamilyTransport.Proofs
open ImportFamily

theorem mixed_first_history (reply : Fin 3 → Nat → NativeResult) (hr : reply ⟨0, by decide⟩ 0 = .values [.int .i32 0]) :
    History (updatingReplies reply) threeBound mixed [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] mixedFirst :=
  .values .initial ⟨hr.symm, rfl⟩

theorem mixed_second_history (reply : Fin 3 → Nat → NativeResult) (h₀ : reply ⟨0, by decide⟩ 0 = .values [.int .i32 0])
    (h₂ : reply ⟨2, by decide⟩ 1 = .values [.int .i32 201]) :
    History (updatingReplies reply) threeBound mixed [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0, .int .i32 201] mixedSecond :=
  .values (mixed_first_history reply h₀) ⟨h₂.symm, rfl⟩

/-- The return lift EXTENDS this exact chosen endpoint; lookup is at its produced store. -/
theorem mixed_return_lift_from {ns : NativeStore 3}
    (hn : NativeHistory (runtimeHost wordReply) threeBound mixed [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] ns)
    (hrel : StoreRel ns mixedFirst) :
    ∃ nt, runtimeHost wordReply (⟨2, by decide⟩ : Fin 3) ns [] (.returned nt (.values [.int .i32 201])) ∧
      NativeHistory (runtimeHost wordReply) threeBound mixed [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0, .int .i32 201] nt ∧
      StoreRel nt mixedSecond ∧ nt.funcs[1]? = some (.host ⟨[], []⟩ (⟨1, by decide⟩ : Fin 3)) ∧
      V1.Execution.Steps (runtimeHost wordReply) (NoStart.initial (prepared threeBound mixed))
        (nativeBody threeBound [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0, .int .i32 201] nt) := by
  obtain ⟨nt, hh, ht⟩ := runtime_reply_lift wordReply threeBound mixed ⟨2, by decide⟩ _ _ _
    (mixed_first_history wordReply rfl) ns hn hrel (.values [.int .i32 201]) mixedSecond ⟨rfl, rfl⟩
  have hn' : NativeHistory (runtimeHost wordReply) threeBound mixed [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0, .int .i32 201] nt := .values hn hh
  exact ⟨nt, hh, hn', ht, runtime_lookup wordReply threeBound mixed _ _ _ _ hn',
    native_history_reached (runtime_lookup wordReply threeBound mixed) hn'⟩

/-- A MULTI-CALL suffix starts at this already-selected noninitial endpoint. -/
theorem mixed_suffix_lift_from {ns : NativeStore 3}
    (hn : NativeHistory (runtimeHost wordReply) threeBound mixed [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] ns)
    (hrel : StoreRel ns mixedFirst) :
    ∃ nt, Segment (nativeReplies (runtimeHost wordReply)) [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] ns
      [⟨0, by decide⟩] [.int .i32 0, .int .i32 201, .int .i32 102] nt ∧ StoreRel nt mixedTrap := by
  have h₂ : Segment (updatingReplies wordReply) [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] mixedFirst
      [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0, .int .i32 201] mixedSecond := .values .initial ⟨rfl, rfl⟩
  have h₃ : Segment (updatingReplies wordReply) [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] mixedFirst
      [⟨0, by decide⟩] [.int .i32 0, .int .i32 201, .int .i32 102] mixedTrap := .values h₂ ⟨rfl, rfl⟩
  exact segment_lift_from (runtime_reply_lift wordReply threeBound mixed) (mixed_first_history wordReply rfl) hn hrel h₃

theorem mixed_threaded_return :
    ∃ ns nt, NativeHistory (runtimeHost wordReply) threeBound mixed [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] ns ∧
      StoreRel ns mixedFirst ∧ runtimeHost wordReply (⟨2, by decide⟩ : Fin 3) ns [] (.returned nt (.values [.int .i32 201])) ∧
      NativeHistory (runtimeHost wordReply) threeBound mixed [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0, .int .i32 201] nt ∧
      StoreRel nt mixedSecond := by
  obtain ⟨ns, hn, hrel⟩ := history_lift (runtime_reply_lift wordReply threeBound mixed) (mixed_first_history wordReply rfl)
  obtain ⟨nt, hh, hn', ht, _, _⟩ := mixed_return_lift_from hn hrel
  exact ⟨ns, nt, hn, hrel, hh, hn', ht⟩

/-- Trap lifting likewise extends the already-produced endpoint; no tail lookup after trap. -/
theorem mixed_trap_lift_from {ns : NativeStore 3}
    (hn : NativeHistory (runtimeHost thirdTrapReply) threeBound mixed [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0, .int .i32 201] ns)
    (hrel : StoreRel ns mixedSecond) :
    ∃ nt, runtimeHost thirdTrapReply (⟨1, by decide⟩ : Fin 3) ns [] (.returned nt .trap) ∧ StoreRel nt mixedTrap ∧
      V1.Execution.Instantiation (runtimeHost thirdTrapReply) (input 3) (sourceModule threeBound mixed) (supplied 3) nt (moduleInstance 3) .trap := by
  obtain ⟨nt, hh, ht⟩ := runtime_reply_lift thirdTrapReply threeBound mixed ⟨1, by decide⟩ _ _ _
    (mixed_second_history thirdTrapReply rfl rfl) ns hn hrel .trap mixedTrap ⟨rfl, rfl⟩
  exact ⟨nt, hh, ht, native_instantiation_of_outcome (runtime_lookup thirdTrapReply threeBound mixed) (.trap hn hh) trivial⟩

theorem mixed_trap_reflection :
    ∃ nt, V1.Execution.Instantiation (runtimeHost thirdTrapReply) (input 3) (sourceModule threeBound mixed) (supplied 3) nt (moduleInstance 3) .trap ∧
      StoreRel nt mixedTrap := by
  obtain ⟨ns, hn, hrel⟩ := history_lift (runtime_reply_lift thirdTrapReply threeBound mixed) (mixed_second_history thirdTrapReply rfl rfl)
  obtain ⟨nt, _, ht, hi⟩ := mixed_trap_lift_from hn hrel
  exact ⟨nt, hi, ht⟩

theorem mixed_empty_reflection :
    ∃ nt, V1.Execution.Instantiation (runtimeHost emptyReply) (input 3) (sourceModule threeBound mixed) (supplied 3) nt (moduleInstance 3) (.values []) ∧
      StoreRel nt (mixed.foldl (fun s i => bump i s) (store threeBound mixed)) :=
  native_of_core_outcome (runtime_reply_lift emptyReply threeBound mixed) (runtime_lookup emptyReply threeBound mixed)
    (.values (count_history threeBound mixed)) rfl

theorem mixed_stores : mixedFirst.globals = [(global (⟨0, by decide⟩ : Fin 3)).toCore] ∧
    mixedSecond.globals = [(global (⟨0, by decide⟩ : Fin 3)).toCore, (global (⟨2, by decide⟩ : Fin 3)).toCore] ∧
    mixedTrap.globals = [(global (⟨0, by decide⟩ : Fin 3)).toCore, (global (⟨2, by decide⟩ : Fin 3)).toCore, (global (⟨1, by decide⟩ : Fin 3)).toCore] := ⟨rfl, rfl, rfl⟩
end Silmaril.Wasm.V1.SOS.ImportFamilyTransport.Proofs
