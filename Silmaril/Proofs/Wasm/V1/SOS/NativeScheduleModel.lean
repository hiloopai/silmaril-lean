module
public import Silmaril.Wasm.V1.SOS.NativeSchedule.Defs
import Silmaril.Proofs.Wasm.V1.SOS.NativeSchedule
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.NativeSchedule.Proofs
open Silmaril.Wasm.Execution.Runtime Silmaril.Wasm.V1.Execution

theorem runtime_history_funcs (reply : Bool → Nat → NativeResult)
    {schedule remaining : List Bool} {p : Values} {s : NativeStore}
    (h : History (runtimeHost reply) schedule remaining p s) : s.funcs = (CallSchedule.prepared schedule).store.funcs := by
  induction h with
  | initial => rfl
  | values _ hh ih =>
    have ht := (Silmaril.Wasm.Execution.Host.Outcome.returned.inj hh.2).1
    rw [ht]
    exact ih

theorem runtime_lookup (reply : Bool → Nat → NativeResult) (schedule : List Bool) : Lookup (runtimeHost reply) schedule := by
  intro b remaining p s hp
  rw [runtime_history_funcs reply hp]
  cases b <;> rfl

theorem lookup_zero (host : NativeHost) : Lookup host [] := by
  intro b remaining p s hp
  obtain ⟨pre, he⟩ := segment_suffix hp
  simp at he

theorem zero_instantiation (host : NativeHost) :
    Instantiation host CallSchedule.input (CallSchedule.sourceModule []) [.func ⟨0⟩, .func ⟨1⟩]
      (CallSchedule.prepared []).store (CallSchedule.prepared []).module (.values []) :=
  instantiate_of_outcome (lookup_zero host) (.values .initial) rfl

theorem count_segment (part remaining : List Bool) (p : Values) (s : NativeStore) :
    Segment (runtimeHost emptyReply) (part ++ remaining) p s remaining p
      (part.foldl (fun s b => bump b s) s) := by
  induction part generalizing s with
  | nil => exact .initial
  | cons b part ih =>
    have first : Segment (runtimeHost emptyReply) (b :: part ++ remaining) p s
        (part ++ remaining) p (bump b s) := by
      simpa only [List.append_nil, List.cons_append] using
        (Segment.values Segment.initial (show runtimeHost emptyReply b s [] (.returned (bump b s) (.values [])) from ⟨rfl, rfl⟩))
    exact segment_trans first (ih (bump b s))

theorem count_history (schedule : List Bool) : History (runtimeHost emptyReply) schedule [] []
    (schedule.foldl (fun s b => bump b s) (CallSchedule.prepared schedule).store) := by
  simpa only [List.append_nil] using count_segment schedule [] [] (CallSchedule.prepared schedule).store

theorem count_instantiation (schedule : List Bool) :
    Instantiation (runtimeHost emptyReply) CallSchedule.input (CallSchedule.sourceModule schedule) [.func ⟨0⟩, .func ⟨1⟩]
      (schedule.foldl (fun s b => bump b s) (CallSchedule.prepared schedule).store) (CallSchedule.prepared schedule).module (.values []) :=
  instantiate_of_outcome (runtime_lookup emptyReply schedule) (.values (count_history schedule)) rfl

theorem count_globals (schedule : List Bool) :
    (schedule.foldl (fun s b => bump b s) (CallSchedule.prepared schedule).store).globals = schedule.map global := by
  have aux : ∀ (remaining : List Bool) (s : NativeStore),
      (remaining.foldl (fun s b => bump b s) s).globals = s.globals ++ remaining.map global := by
    intro remaining
    induction remaining with
    | nil => intro s; simp
    | cons b rest ih => intro s; simpa [bump, List.append_assoc] using ih (bump b s)
  exact aux schedule (CallSchedule.prepared schedule).store

theorem mixed_word_history : History (runtimeHost wordReply) CallSchedule.mixed []
    [.int .i32 7, .int .i32 101, .int .i32 9]
    (bump false (bump true (bump false (CallSchedule.prepared CallSchedule.mixed).store))) := by
  have h₁ : History (runtimeHost wordReply) CallSchedule.mixed [true, false] [.int .i32 7]
      (bump false (CallSchedule.prepared CallSchedule.mixed).store) := .values .initial ⟨rfl, rfl⟩
  have h₂ : History (runtimeHost wordReply) CallSchedule.mixed [false] [.int .i32 7, .int .i32 101]
      (bump true (bump false (CallSchedule.prepared CallSchedule.mixed).store)) := .values h₁ ⟨rfl, rfl⟩
  exact .values h₂ ⟨rfl, rfl⟩

theorem mixed_second_seen : Steps (runtimeHost wordReply) (NoStart.initial (CallSchedule.prepared CallSchedule.mixed))
    (wrap (bump false (CallSchedule.prepared CallSchedule.mixed).store)
      (values [.int .i32 7] ++ .invoke (address true) :: calls [false])) := by
  have hp : History (runtimeHost wordReply) CallSchedule.mixed [true, false] [.int .i32 7]
      (bump false (CallSchedule.prepared CallSchedule.mixed).store) := .values .initial ⟨rfl, rfl⟩
  exact (history_reached (runtime_lookup wordReply CallSchedule.mixed) hp).trans
    (Relation.ReflTransGen.single (call_step true _ _ _))

theorem mixed_second_reply :
    (bump false (CallSchedule.prepared CallSchedule.mixed).store).globals = [global false] ∧
    runtimeHost wordReply true (bump false (CallSchedule.prepared CallSchedule.mixed).store) []
      (.returned (bump true (bump false (CallSchedule.prepared CallSchedule.mixed).store)) (.values [.int .i32 101])) :=
  ⟨rfl, rfl, rfl⟩

theorem mixed_word_frame : Steps (runtimeHost wordReply) (NoStart.initial (CallSchedule.prepared CallSchedule.mixed))
    (resultFrame (bump false (bump true (bump false (CallSchedule.prepared CallSchedule.mixed).store)))
      (.values [.int .i32 7, .int .i32 101, .int .i32 9])) :=
  outcome_frame (runtime_lookup wordReply CallSchedule.mixed) (.values mixed_word_history)

theorem mixed_trap_instantiation : Instantiation (runtimeHost rightTrapReply) CallSchedule.input
    (CallSchedule.sourceModule CallSchedule.mixed) [.func ⟨0⟩, .func ⟨1⟩]
    (bump true (bump false (CallSchedule.prepared CallSchedule.mixed).store)) (CallSchedule.prepared CallSchedule.mixed).module .trap := by
  have hp : History (runtimeHost rightTrapReply) CallSchedule.mixed [true, false] [.int .i32 7]
      (bump false (CallSchedule.prepared CallSchedule.mixed).store) := .values .initial ⟨rfl, rfl⟩
  exact instantiate_of_outcome (runtime_lookup rightTrapReply CallSchedule.mixed) (.trap hp ⟨rfl, rfl⟩) trivial
end Silmaril.Wasm.V1.SOS.NativeSchedule.Proofs
