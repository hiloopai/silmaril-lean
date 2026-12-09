module
public import Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.Defs
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.Proofs
open NativeSchedule Silmaril.Wasm.Execution.Runtime

theorem runtime_history_erase (reply : Bool → Nat → NativeResult) (D : Bool → Nat → Prop)
    {schedule remaining : List Bool} {p : Values} {s : NativeStore}
    (hp : History (runtimeHost reply D) schedule remaining p s) : History (NativeSchedule.runtimeHost reply) schedule remaining p s := by
  induction hp with
  | initial => exact .initial
  | values _ hh ih =>
    rcases hh with hh | ⟨_, he, _⟩
    · exact .values ih hh
    · cases he

theorem runtime_history_include (reply : Bool → Nat → NativeResult) (D : Bool → Nat → Prop)
    {schedule remaining : List Bool} {p : Values} {s : NativeStore}
    (hp : History (NativeSchedule.runtimeHost reply) schedule remaining p s) : History (runtimeHost reply D) schedule remaining p s := by
  induction hp with
  | initial => exact .initial
  | values _ hh ih => exact .values ih (.inl hh)

theorem runtime_lookup (reply : Bool → Nat → NativeResult) (D : Bool → Nat → Prop) (schedule : List Bool) :
    Lookup (runtimeHost reply D) schedule := by
  intro b remaining p s hp
  exact NativeSchedule.runtime_lookup reply schedule b remaining p s (runtime_history_erase reply D hp)

theorem runtime_reply_lift (reply : Bool → Nat → NativeResult) (D : Bool → Nat → Prop) (schedule : List Bool) :
    ReplyLift (runtimeHost reply D) (coreReplies reply) schedule := by
  intro b remaining p cs hp ns hn hrel r ct hr
  obtain ⟨nt, hh, ht⟩ := NativeSchedule.runtime_reply_lift reply schedule b remaining p cs hp ns
    (runtime_history_erase reply D hn) hrel r ct hr
  exact ⟨nt, .inl hh, ht⟩

theorem runtime_D_lift (reply : Bool → Nat → NativeResult) (D : Bool → Nat → Prop) (schedule : List Bool) :
    DLift (runtimeHost reply D) (coreReplies reply) (fun b s => D b s.globals.length) schedule := by
  intro b remaining p cs hp ns hn hrel hD
  exact .inr ⟨rfl, rfl, by simpa only [NativeSchedule.related_length hrel] using hD⟩

theorem runtime_compatible (reply : Bool → Nat → NativeResult) (D : Bool → Nat → Prop) :
    HostSemantics.Compatible V1.Func.toLime (runtimeHost reply D) (runtimeHost reply D) := by
  intro b s args out ho
  rcases ho with ho | ho
  · exact .inl (NativeSchedule.runtime_compatible reply b s args out ho)
  · rcases ho with ⟨ha, rfl, hD⟩
    exact .inr ⟨ha, rfl, hD⟩

theorem core_compatible (reply : Bool → Nat → NativeResult) (D : Bool → Nat → Prop) :
    Silmaril.Wasm.Lime1.Execution.HostCompatible (runtimeHost reply D) (coreHost reply D) := by
  constructor
  · intro b s args t r ho hwf
    rcases ho with ⟨_, he⟩ | ⟨_, he, _⟩
    · cases he; exact ⟨NativeSchedule.bump_wf b s hwf, NativeSchedule.bump_frontier b s⟩
    · cases he
  · intro b s args out sc ho hs
    have hlen : sc.globals.length = s.globals.length := by
      have hh := congrArg (fun t : Silmaril.Wasm.Execution.Core.Store Bool => t.globals.length) hs
      simpa only [Silmaril.Wasm.Lime1.Execution.ToCore.Store.erase, Silmaril.Wasm.Execution.Runtime.Store.toCore, List.length_map] using hh
    rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl, hD⟩
    · refine ⟨.returned (CallSchedule.bump b sc) (reply b s.globals.length).toCore, ⟨rfl, rfl, ?_⟩, ?_, rfl⟩
      · rw [← hlen]; rfl
      · change Silmaril.Wasm.Lime1.Execution.ToCore.Store.erase (CallSchedule.bump b sc) = (NativeSchedule.bump b s).toCore
        rw [NativeSchedule.erase_bump, hs, NativeSchedule.bump_square]
    · exact ⟨.diverged, ⟨rfl, by simpa only [hlen] using hD⟩, trivial⟩

/-- A target may add D while both unilateral contracts still hold for a return-only source. -/
theorem finite_core_compatible (reply : Bool → Nat → NativeResult) (D : Bool → Nat → Prop) :
    Silmaril.Wasm.Lime1.Execution.HostCompatible (NativeSchedule.runtimeHost reply) (coreHost reply D) := by
  obtain ⟨hw, hm⟩ := core_compatible reply D
  constructor
  · intro b s args t r ho hf
    exact hw b s args t r (.inl ho) hf
  · intro b s args out sc ho hs
    exact hm b s args out sc (.inl ho) hs
end Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.Proofs
