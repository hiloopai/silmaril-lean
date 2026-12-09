module
public import Silmaril.Wasm.V1.SOS.ImportFamily.Defs
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyAdmission
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyCoreAdmission
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyHistory
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNative
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyFinite
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamily.Proofs
open Silmaril.Wasm.Execution.Runtime
variable {k : Nat}

theorem runtime_history_funcs (reply : Fin k → Nat → NativeResult) {hk : Bound k} {schedule remaining : List (Fin k)} {p : Values} {s : NativeStore k}
    (h : NativeHistory (runtimeHost reply) hk schedule remaining p s) : s.funcs = (prepared hk schedule).store.funcs := by
  induction h with
  | initial => rfl
  | values _ hr ih =>
    have ht := (Silmaril.Wasm.Execution.Host.Outcome.returned.inj hr.2).1
    rw [ht]
    exact ih

theorem runtime_lookup (reply : Fin k → Nat → NativeResult) (hk : Bound k) (schedule : List (Fin k)) :
    NativeLookup (runtimeHost reply) hk schedule := by
  intro i remaining p s hp
  rw [runtime_history_funcs reply hp]
  exact prepared_lookup hk schedule i

theorem updating_adequate (reply : Fin k → Nat → NativeResult) (hk : Bound k) (schedule : List (Fin k)) :
    Adequate (updatingHost reply) (updatingReplies reply) hk schedule := by
  intro i rest p s hp t r
  constructor
  · rintro ⟨_, he⟩
    cases he
    exact ⟨reply i s.globals.length, ⟨rfl, rfl⟩, rfl⟩
  · rintro ⟨q, ⟨rfl, rfl⟩, rfl⟩
    exact ⟨rfl, rfl⟩

theorem updating_history_funcs (reply : Fin k → Nat → NativeResult) {hk : Bound k} {schedule remaining : List (Fin k)}
    {p : Values} {s : Silmaril.Wasm.Execution.Core.Store (Fin k)} (h : History (updatingReplies reply) hk schedule remaining p s) :
    s.funcs = (store hk schedule).funcs := by
  induction h with
  | initial => rfl
  | values _ hr ih => rcases hr with ⟨_, rfl⟩; exact ih

theorem updating_lookup (reply : Fin k → Nat → NativeResult) (hk : Bound k) (schedule : List (Fin k)) :
    Lookup (updatingReplies reply) hk schedule := by
  intro i remaining p s hp
  rw [updating_history_funcs reply hp]
  exact store_lookup hk schedule i

theorem native_count_history (hk : Bound k) (schedule : List (Fin k)) :
    NativeHistory (runtimeHost emptyReply) hk schedule [] []
      (schedule.foldl (fun s i => nativeBump i s) (prepared hk schedule).store) := by
  simpa only [List.append_nil] using
    (empty_segment nativeBump (R := nativeReplies (runtimeHost emptyReply)) (by intro i s; exact ⟨rfl, rfl⟩)
      schedule [] [] (prepared hk schedule).store)

theorem native_count_instantiation (hk : Bound k) (schedule : List (Fin k)) :
    V1.Execution.Instantiation (runtimeHost emptyReply) (input k) (sourceModule hk schedule) (supplied k)
      (schedule.foldl (fun s i => nativeBump i s) (prepared hk schedule).store) (moduleInstance k) (.values []) :=
  native_instantiation_of_outcome (runtime_lookup emptyReply hk schedule) (.values (native_count_history hk schedule)) rfl

theorem count_history (hk : Bound k) (schedule : List (Fin k)) :
    History (updatingReplies emptyReply) hk schedule [] []
      (schedule.foldl (fun s i => bump i s) (store hk schedule)) := by
  simpa only [List.append_nil] using
    (empty_segment bump (R := updatingReplies emptyReply) (by intro i s; exact ⟨rfl, rfl⟩)
      schedule [] [] (store hk schedule))

theorem count_finish (hk : Bound k) (schedule : List (Fin k)) :
    Silmaril.Wasm.Execution.Core.Entry.Finishes .spec (updatingHost emptyReply) (entry hk schedule)
      (done (schedule.foldl (fun s i => bump i s) (store hk schedule)) (.values [])) (.values []) :=
  finishes_of_outcome (updating_adequate emptyReply hk schedule) (updating_lookup emptyReply hk schedule)
    (.values (count_history hk schedule)) rfl

theorem every_entry_count_finish (hk : Bound k) (schedule : List (Fin k)) {c : Silmaril.Wasm.Execution.Core.Config (Fin k)}
    (hi : Silmaril.Wasm.Execution.Core.Instantiate .spec (updatingHost emptyReply) ((input k).mapCode V1.Func.toLime).toCore
      (source hk schedule) (coreSupplied k) c) :
    Silmaril.Wasm.Execution.Core.Entry.Finishes .spec (updatingHost emptyReply) c
      (done (schedule.foldl (fun s i => bump i s) (store hk schedule)) (.values [])) (.values []) := by
  rw [instantiate_inv hk schedule hi]
  exact count_finish hk schedule

theorem native_count_globals (hk : Bound k) (schedule : List (Fin k)) :
    (schedule.foldl (fun s i => nativeBump i s) (prepared hk schedule).store).globals = schedule.map global := by
  have aux : ∀ (remaining : List (Fin k)) (s : NativeStore k),
      (remaining.foldl (fun s i => nativeBump i s) s).globals = s.globals ++ remaining.map global := by
    intro remaining
    induction remaining with
    | nil => intro s; simp
    | cons i rest ih => intro s; simpa [nativeBump, List.append_assoc] using ih (nativeBump i s)
  exact aux schedule (prepared hk schedule).store

theorem count_globals (hk : Bound k) (schedule : List (Fin k)) :
    (schedule.foldl (fun s i => bump i s) (store hk schedule)).globals = schedule.map (fun i => (global i).toCore) := by
  have aux : ∀ (remaining : List (Fin k)) (s : Silmaril.Wasm.Execution.Core.Store (Fin k)),
      (remaining.foldl (fun s i => bump i s) s).globals = s.globals ++ remaining.map (fun i => (global i).toCore) := by
    intro remaining
    induction remaining with
    | nil => intro s; simp
    | cons i rest ih => intro s; simpa [bump, List.append_assoc] using ih (bump i s)
  exact aux schedule (store hk schedule)
end Silmaril.Wasm.V1.SOS.ImportFamily.Proofs
