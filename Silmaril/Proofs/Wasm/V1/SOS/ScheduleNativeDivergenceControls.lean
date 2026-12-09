module
public import Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.Defs
import Silmaril.Proofs.Wasm.V1.SOS.ScheduleNativeDivergence
import Silmaril.Proofs.Wasm.V1.SOS.ScheduleNativeDivergenceObservations
import Silmaril.Proofs.Wasm.V1.SOS.ScheduleNativeDivergenceInstances
import Silmaril.Proofs.Wasm.V1.SOS.ScheduleNativeDivergenceWitness
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.Proofs
open NativeSchedule Silmaril.Wasm.Execution.Runtime Silmaril.Wasm.V1.Execution

theorem singleton_right_divergence : InstantiationDiverges (runtimeHost emptyReply (fun b k => b = true ∧ k = 0))
    CallSchedule.input (CallSchedule.sourceModule [true]) [.func ⟨0⟩, .func ⟨1⟩] :=
  native_of_reached (runtime_lookup _ _ _) ⟨true, [], [], _, .initial, .inr ⟨rfl, rfl, rfl, rfl⟩⟩

theorem two_import_divergence : InstantiationDiverges (runtimeHost wordReply rightAtOne)
    CallSchedule.input (CallSchedule.sourceModule [false, true]) [.func ⟨0⟩, .func ⟨1⟩] := by
  have hp : History (runtimeHost wordReply rightAtOne) [false, true] [true] [.int .i32 7]
      (bump false (CallSchedule.prepared [false, true]).store) := .values .initial (.inl ⟨rfl, rfl⟩)
  exact native_of_reached (runtime_lookup _ _ _) ⟨true, [], [.int .i32 7], _, hp, .inr ⟨rfl, rfl, rfl, rfl⟩⟩

theorem zero_observations (D : Bool → Nat → Prop) :
    V1.Execution.behavioursOf (runtimeHost emptyReply D) (NoStart.initial (CallSchedule.prepared [])) = {.returns []} := by
  ext b
  rw [runtime_observation_iff]
  change Behaviour.map Value.toCore b ∈ Silmaril.Wasm.Execution.Core.behavioursOf .spec
    (ScheduleDivergence.updatingDHost CallSchedule.emptyReply (fun b s => D b s.globals.length)) (CallSchedule.entry []) ↔ _
  rw [ScheduleDivergence.zero_observations]
  cases b <;> simp [Behaviour.map]

/-- Second returned lift extends arbitrary chosen ns; D then lifts at precisely its
produced endpoint nt, now pending tokenfalse with prefix[7,101], not reset ns. -/
theorem chosen_reply_then_D (ns : NativeStore)
    (hn : History (runtimeHost wordReply (fun b k => b = false ∧ k = 2)) CallSchedule.mixed [true, false] [.int .i32 7] ns)
    (hrel : StoreRel ns (CallSchedule.bump false (CallSchedule.store CallSchedule.mixed))) :
    ∃ nt, runtimeHost wordReply (fun b k => b = false ∧ k = 2) true ns [] (.returned nt (.values [.int .i32 101])) ∧
      History (runtimeHost wordReply (fun b k => b = false ∧ k = 2)) CallSchedule.mixed [false] [.int .i32 7, .int .i32 101] nt ∧
      StoreRel nt (CallSchedule.bump true (CallSchedule.bump false (CallSchedule.store CallSchedule.mixed))) ∧
      runtimeHost wordReply (fun b k => b = false ∧ k = 2) false nt [] .diverged := by
  have h₁ : CallSchedule.History (coreReplies wordReply) CallSchedule.mixed [true, false] [.int .i32 7]
      (CallSchedule.bump false (CallSchedule.store CallSchedule.mixed)) := .values .initial ⟨rfl, rfl⟩
  have h₂ : CallSchedule.History (coreReplies wordReply) CallSchedule.mixed [false] [.int .i32 7, .int .i32 101]
      (CallSchedule.bump true (CallSchedule.bump false (CallSchedule.store CallSchedule.mixed))) := .values h₁ ⟨rfl, rfl⟩
  obtain ⟨nt, ht, hr⟩ := runtime_reply_lift wordReply (fun b k => b = false ∧ k = 2) CallSchedule.mixed
    true [false] [.int .i32 7] _ h₁ ns hn hrel (.values [.int .i32 101]) _ ⟨rfl, rfl⟩
  have hn₂ : History (runtimeHost wordReply (fun b k => b = false ∧ k = 2)) CallSchedule.mixed [false] [.int .i32 7, .int .i32 101] nt := .values hn ht
  exact ⟨nt, ht, hn₂, hr, runtime_D_lift wordReply (fun b k => b = false ∧ k = 2) CallSchedule.mixed
    false [] [.int .i32 7, .int .i32 101] _ h₂ nt hn₂ hr ⟨rfl, rfl⟩⟩

/-- Inhabited pending HOST1 after actual first return/prefix7: even both forward
contracts + consistent finite ReplyLift + precise lookup cannot supply DLift. -/
theorem forward_reply_not_D_lift :
    HostSemantics.Compatible V1.Func.toLime (NativeSchedule.runtimeHost wordReply) (NativeSchedule.runtimeHost wordReply) ∧
    Silmaril.Wasm.Lime1.Execution.HostCompatible (NativeSchedule.runtimeHost wordReply) (coreHost wordReply (fun _ _ => True)) ∧
    ReplyLift (NativeSchedule.runtimeHost wordReply) (coreReplies wordReply) CallSchedule.mixed ∧
    Lookup (NativeSchedule.runtimeHost wordReply) CallSchedule.mixed ∧
    ¬ DLift (NativeSchedule.runtimeHost wordReply) (coreReplies wordReply) (fun _ _ => True) CallSchedule.mixed := by
  refine ⟨NativeSchedule.runtime_compatible wordReply, finite_core_compatible wordReply _,
    NativeSchedule.runtime_reply_lift wordReply _, NativeSchedule.runtime_lookup wordReply _, ?_⟩
  intro hl
  have hc : CallSchedule.History (coreReplies wordReply) CallSchedule.mixed [true, false] [.int .i32 7]
      (CallSchedule.bump false (CallSchedule.store CallSchedule.mixed)) := .values .initial ⟨rfl, rfl⟩
  have hn : History (NativeSchedule.runtimeHost wordReply) CallSchedule.mixed [true, false] [.int .i32 7]
      (bump false (CallSchedule.prepared CallSchedule.mixed).store) := .values .initial ⟨rfl, rfl⟩
  have ho := hl true [false] [.int .i32 7] _ hc _ hn (NativeSchedule.related_bump false (initial_related _)) trivial
  cases ho.2

/-- No-response is not divergence: the existing public observer has no behaviour.
The policy has neither returned replies nor D; preparation and pending initial
histories remain genuine, not a preparation-failure surrogate. -/
theorem absent_observations :
    V1.Execution.behavioursOf (fun _ _ _ _ => False) (NoStart.initial (CallSchedule.prepared [true])) = ∅ := by
  let R : CallSchedule.Replies := fun _ _ _ _ => False
  let D : Bool → Silmaril.Wasm.Execution.Core.Store Bool → Prop := fun _ _ => False
  let src : NativeHost := fun _ _ _ _ => False
  let lime : Silmaril.Wasm.Lime1.Execution.HostSemantics Bool := fun _ _ _ _ => False
  let host : Silmaril.Wasm.Execution.Core.HostSemantics Bool := fun _ _ _ _ => False
  have ha : CallSchedule.Adequate host R [true] := by
    intro b remaining p s hp t r
    simp [host, R]
  have hlc : CallSchedule.Lookup R [true] := CallSchedule.lookup_of_after (by
    intro b next remaining p s q t hp hr
    exact hr.elim)
  have hd : ScheduleDivergence.DivergenceAdequate host R D [true] := by
    intro b remaining p s hp
    rfl
  have hs : ReplyLift src R [true] := by
    intro b remaining p cs hp ns hn hr r ct hout
    exact hout.elim
  have hD : DLift src R D [true] := by
    intro b remaining p cs hp ns hn hr hout
    exact hout.elim
  have hln : Lookup src [true] := lookup_of_after (by
    intro b next remaining p s q t hp hr
    exact hr.elim)
  have hsl : HostSemantics.Compatible V1.Func.toLime src lime := by
    intro b s args out ho
    exact ho.elim
  have hlh : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host := by
    constructor
    · intro b s args t r ho hwf; exact ho.elim
    · intro b s args out cs ho hr; exact ho.elim
  have hvals (t : Silmaril.Wasm.Execution.Core.Store Bool) (p : Values) : ¬ CallSchedule.Outcome R [true] t (.values p) := by
    intro ho
    cases ho with
    | values hp => cases hp with | values _ hr => exact hr.elim
  have htrap (t : Silmaril.Wasm.Execution.Core.Store Bool) : ¬ CallSchedule.Outcome R [true] t .trap := by
    intro ho
    cases ho with | trap _ hr => exact hr.elim
  have hrd : ¬ ScheduleDivergence.ReachedD R D [true] := by
    rintro ⟨b, remaining, p, s, hp, he⟩
    exact he
  ext b
  rw [native_behaviour_cases ha hlc hd hs hD hln hsl hlh]
  simp [hvals, htrap, hrd]
end Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.Proofs
