module
public import Silmaril.Wasm.V1.SOS.ImportFamilyNativeDivergence.Defs
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeDivergence.Native
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamilyNativeDivergence.Proofs
open ImportFamily ImportFamilyTransport Silmaril.Wasm.Execution.Runtime
variable {k : Nat} {src : NativeHost k} {R : CoreReplies k} {hk : Bound k} {schedule : List (Fin k)}
variable {D : Fin k → Silmaril.Wasm.Execution.Core.Store (Fin k) → Prop}
variable {lime : Silmaril.Wasm.Lime1.Execution.HostSemantics (Fin k)} {host : Silmaril.Wasm.Execution.Core.HostSemantics (Fin k)}
variable (ha : Adequate host R hk schedule) (hlc : Lookup R hk schedule)
variable (hD : ImportFamilyDivergence.DivergenceAdequate host R D hk schedule)
include ha hlc hD

theorem core_behaviour_cases (b : Behaviour Silmaril.Wasm.Execution.Core.Val) :
    b ∈ Silmaril.Wasm.Execution.Core.behavioursOf .spec host (entry hk schedule) ↔
      ((∃ t, Outcome R schedule (store hk schedule) t .trap) ∧ b = .traps) ∨
      ((∃ t, Outcome R schedule (store hk schedule) t (.values [])) ∧ b = .returns []) ∨
      (ImportFamilyDivergence.ReachedD R D hk schedule ∧ b = .diverges) := by
  rw [ImportFamilyDivergence.behaviour_iff ha hlc hD (exists_entry hk schedule host) b]
  constructor
  · rintro (⟨t, r, hr, hv, hb⟩ | ⟨hb, hreach⟩)
    · cases r with
      | trap => exact .inl ⟨⟨t, hr⟩, hb⟩
      | values p =>
        change p = [] at hv
        subst p
        exact .inr (.inl ⟨⟨t, hr⟩, hb⟩)
    · exact .inr (.inr ⟨hreach, hb⟩)
  · rintro (⟨⟨t, hr⟩, rfl⟩ | ⟨⟨t, hr⟩, rfl⟩ | ⟨hreach, rfl⟩)
    · exact .inl ⟨t, .trap, hr, trivial, rfl⟩
    · exact .inl ⟨t, .values [], hr, rfl, rfl⟩
    · exact .inr ⟨rfl, hreach⟩

variable (hs : ReplyLift src R hk schedule) (hd : DLift src R D hk schedule) (hln : NativeLookup src hk schedule)
variable (hl : HostSemantics.Compatible V1.Func.toLime src lime) (hc : Silmaril.Wasm.Lime1.Execution.HostCompatible lime host)
include hs hd hln hl hc

theorem native_behaviour_cases (b : Behaviour Value) :
    b ∈ V1.Execution.behavioursOf src (NoStart.initial (prepared hk schedule)) ↔
      ((∃ t, Outcome R schedule (store hk schedule) t .trap) ∧ b = .traps) ∨
      ((∃ t, Outcome R schedule (store hk schedule) t (.values [])) ∧ b = .returns []) ∨
      (ImportFamilyDivergence.ReachedD R D hk schedule ∧ b = .diverges) := by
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
    · exact .inr (.inr ⟨(divergence_iff ha hlc hD hs hd hln hl hc).mp (instantiation_divergence_iff_initial.mpr hdiv), hb⟩)
  · rintro (⟨⟨ct, hr⟩, rfl⟩ | ⟨⟨ct, hr⟩, rfl⟩ | ⟨hdiv, rfl⟩)
    · obtain ⟨nt, hn, _⟩ := native_of_core_outcome hs hln hr trivial
      obtain ⟨d, hrun, he⟩ := (finite_run_iff .trap).mpr ⟨nt, hn⟩
      exact V1.Execution.mem_behavioursOf hrun he
    · obtain ⟨nt, hn, _⟩ := native_of_core_outcome hs hln hr rfl
      obtain ⟨d, hrun, he⟩ := (finite_run_iff (.values [])).mpr ⟨nt, hn⟩
      exact V1.Execution.mem_behavioursOf hrun he
    · exact .inr ⟨rfl, instantiation_divergence_iff_initial.mp ((divergence_iff ha hlc hD hs hd hln hl hc).mpr hdiv)⟩

theorem observation_iff (b : Behaviour Value) :
    b ∈ V1.Execution.behavioursOf src (NoStart.initial (prepared hk schedule)) ↔
      Behaviour.map Value.toCore b ∈ Silmaril.Wasm.Execution.Core.behavioursOf .spec host (entry hk schedule) := by
  rw [native_behaviour_cases ha hlc hD hs hd hln hl hc b, core_behaviour_cases ha hlc hD (Behaviour.map Value.toCore b)]
  cases b <;> simp [Behaviour.map]

theorem observations :
    Behaviour.mapSet Value.toCore (V1.Execution.behavioursOf src (NoStart.initial (prepared hk schedule))) =
      Silmaril.Wasm.Execution.Core.behavioursOf .spec host (entry hk schedule) := by
  ext b
  constructor
  · rintro ⟨a, ha', rfl⟩
    exact (observation_iff ha hlc hD hs hd hln hl hc a).mp ha'
  · intro hb
    rcases (core_behaviour_cases ha hlc hD b).mp hb with ⟨ht, rfl⟩ | ⟨ht, rfl⟩ | ⟨ht, rfl⟩
    · exact ⟨.traps, (native_behaviour_cases ha hlc hD hs hd hln hl hc _).mpr (.inl ⟨ht, rfl⟩), rfl⟩
    · exact ⟨.returns [], (native_behaviour_cases ha hlc hD hs hd hln hl hc _).mpr (.inr (.inl ⟨ht, rfl⟩)), rfl⟩
    · exact ⟨.diverges, (native_behaviour_cases ha hlc hD hs hd hln hl hc _).mpr (.inr (.inr ⟨ht, rfl⟩)), rfl⟩

theorem instantiated_observations {c : Silmaril.Wasm.Execution.Core.Config (Fin k)}
    (hi : Silmaril.Wasm.Execution.Core.Instantiate .spec host ((input k).mapCode V1.Func.toLime).toCore
      (source hk schedule) (coreSupplied k) c) :
    Behaviour.mapSet Value.toCore (V1.Execution.behavioursOf src (NoStart.initial (prepared hk schedule))) =
      Silmaril.Wasm.Execution.Core.behavioursOf .spec host c := by
  rw [instantiate_inv hk schedule hi]
  exact observations ha hlc hD hs hd hln hl hc
end Silmaril.Wasm.V1.SOS.ImportFamilyNativeDivergence.Proofs
