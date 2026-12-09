module
public import Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.Defs
import Silmaril.Proofs.Wasm.V1.SOS.ScheduleNativeDivergence
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.Proofs
open NativeSchedule Silmaril.Wasm.Execution.Runtime
variable {src : NativeHost} {R : CallSchedule.Replies} {schedule : List Bool}
variable {D : Bool → Silmaril.Wasm.Execution.Core.Store Bool → Prop}
variable {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics Bool} {host : Silmaril.Wasm.Execution.Core.HostSemantics Bool}
variable (ha : CallSchedule.Adequate host R schedule) (hlc : CallSchedule.Lookup R schedule)
variable (hD : ScheduleDivergence.DivergenceAdequate host R D schedule)
variable (hs : ReplyLift src R schedule) (hd : DLift src R D schedule) (hln : Lookup src schedule)
variable (hl : HostSemantics.Compatible V1.Func.toLime src lime) (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host)
include ha hlc hD hs hd hln hl hc

theorem native_behaviour_cases (b : Behaviour Value) :
    b ∈ V1.Execution.behavioursOf src (NoStart.initial (CallSchedule.prepared schedule)) ↔
      ((∃ t, CallSchedule.Outcome R schedule t .trap) ∧ b = .traps) ∨
      ((∃ t, CallSchedule.Outcome R schedule t (.values [])) ∧ b = .returns []) ∨
      (ScheduleDivergence.ReachedD R D schedule ∧ b = .diverges) := by
  constructor
  · rintro (⟨d, r, hrun, he, hb⟩ | ⟨hb, hdiv⟩)
    · obtain ⟨nt, hn⟩ := (finite_run_iff r).mp ⟨d, hrun, he⟩
      obtain ⟨ct, hr, hv, _⟩ := (projected_instantiation_iff ha hlc hs hln hl hc (fun _ => True) r).mp ⟨nt, hn, trivial⟩
      cases r with
      | trap => exact .inl ⟨⟨ct, hr⟩, hb⟩
      | values p =>
        change p = [] at hv
        subst p
        exact .inr (.inl ⟨⟨ct, hr⟩, hb⟩)
    · exact .inr (.inr ⟨(divergence_iff ha hlc hD hs hd hln hl hc).mp
        (instantiation_divergence_iff_initial.mpr hdiv), hb⟩)
  · rintro (⟨⟨ct, hr⟩, rfl⟩ | ⟨⟨ct, hr⟩, rfl⟩ | ⟨hdiv, rfl⟩)
    · obtain ⟨nt, hn, _⟩ := native_of_core_outcome hs hln hr trivial
      obtain ⟨d, hrun, he⟩ := (finite_run_iff .trap).mpr ⟨nt, hn⟩
      exact V1.Execution.mem_behavioursOf hrun he
    · obtain ⟨nt, hn, _⟩ := native_of_core_outcome hs hln hr rfl
      obtain ⟨d, hrun, he⟩ := (finite_run_iff (.values [])).mpr ⟨nt, hn⟩
      exact V1.Execution.mem_behavioursOf hrun he
    · exact .inr ⟨rfl, instantiation_divergence_iff_initial.mp ((divergence_iff ha hlc hD hs hd hln hl hc).mpr hdiv)⟩

theorem observation_iff (b : Behaviour Value) :
    b ∈ V1.Execution.behavioursOf src (NoStart.initial (CallSchedule.prepared schedule)) ↔
      Behaviour.map Value.toCore b ∈ Silmaril.Wasm.Execution.Core.behavioursOf .spec host (CallSchedule.entry schedule) := by
  rw [native_behaviour_cases ha hlc hD hs hd hln hl hc b,
    ScheduleDivergence.behaviour_cases ha hlc hD (Behaviour.map Value.toCore b)]
  cases b <;> simp [Behaviour.map]

theorem observations :
    Behaviour.mapSet Value.toCore (V1.Execution.behavioursOf src (NoStart.initial (CallSchedule.prepared schedule))) =
      Silmaril.Wasm.Execution.Core.behavioursOf .spec host (CallSchedule.entry schedule) := by
  ext b
  constructor
  · rintro ⟨a, ha', rfl⟩
    exact (observation_iff ha hlc hD hs hd hln hl hc a).mp ha'
  · intro hb
    rcases (ScheduleDivergence.behaviour_cases ha hlc hD b).mp hb with ⟨ht, rfl⟩ | ⟨ht, rfl⟩ | ⟨ht, rfl⟩
    · exact ⟨.traps, (native_behaviour_cases ha hlc hD hs hd hln hl hc _).mpr (.inl ⟨ht, rfl⟩), rfl⟩
    · exact ⟨.returns [], (native_behaviour_cases ha hlc hD hs hd hln hl hc _).mpr (.inr (.inl ⟨ht, rfl⟩)), rfl⟩
    · exact ⟨.diverges, (native_behaviour_cases ha hlc hD hs hd hln hl hc _).mpr (.inr (.inr ⟨ht, rfl⟩)), rfl⟩

theorem instantiated_observations {c : Silmaril.Wasm.Execution.Core.Config Bool}
    (hi : Silmaril.Wasm.Execution.Core.Instantiate .spec host (CallSchedule.input.mapCode V1.Func.toLime).toCore
      (CallSchedule.source schedule) [.func 0, .func 1] c) :
    Behaviour.mapSet Value.toCore (V1.Execution.behavioursOf src (NoStart.initial (CallSchedule.prepared schedule))) =
      Silmaril.Wasm.Execution.Core.behavioursOf .spec host c := by
  rw [CallSchedule.instantiate_inv schedule hi]
  exact observations ha hlc hD hs hd hln hl hc
end Silmaril.Wasm.V1.SOS.ScheduleNativeDivergence.Proofs
