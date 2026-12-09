module
public import Silmaril.Wasm.V1.SOS.ImportFamilyNativeTraces.Defs
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeTraces.Trace
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamilyNativeTraces.Proofs
open ImportFamily ImportFamilyNativeFinite Silmaril.Wasm.Execution.Runtime V1.Execution

theorem eligible_self_step {k : Nat} {host : NativeHost k} {R : Policy k} {hk : Bound k} {schedule : List (Fin k)}
    (hl : Lookup R hk schedule) {c : V1.Execution.Config (Fin k)} (he : Eligible host R hk schedule c) : Step host c c := by
  obtain ⟨i, remaining, p, s, hh, rfl, hD⟩ := he
  exact (parked_step_iff host hk i remaining p s (hl _ _ _ _ hh) _).mpr (.inr (.inr ⟨hD, rfl⟩))

/-- Actual native global divergence, classified DIRECTLY by the original-trace theorem. -/
theorem divergence_iff {k : Nat} {host : NativeHost k} {R : Policy k} {hk : Bound k} {schedule : List (Fin k)}
    (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule) :
    Diverges host (NoStart.initial (prepared hk schedule)) ↔ ReachedD host R hk schedule := by
  constructor
  · rintro ⟨g, h0, hs⟩
    obtain ⟨_, i, remaining, p, s, hh, _, hD, _⟩ := original_first_self_step ha hl g h0 hs
    exact ⟨i, remaining, p, s, hh, hD⟩
  · rintro ⟨i, remaining, p, s, hh, hD⟩
    have hp := pending_prefix ha hl hh
    have hself := eligible_self_step hl (c := parked hk i remaining p s) ⟨i, remaining, p, s, hh, rfl, hD⟩
    exact InfiniteTrace.of_steps hp ⟨(fun _ => parked hk i remaining p s), rfl, (fun _ => hself)⟩

theorem instantiation_divergence_iff {k : Nat} {host : NativeHost k} {R : Policy k} {hk : Bound k} {schedule : List (Fin k)}
    (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule) :
    InstantiationDiverges host (input k) (sourceModule hk schedule) (supplied k) ↔ ReachedD host R hk schedule := by
  constructor
  · rintro ⟨_, _, p, hp, ht⟩
    rw [prepare_exact hk schedule] at hp
    cases hp
    exact (divergence_iff ha hl).mp ht
  · intro hD
    exact ⟨valid hk schedule, imports hk schedule, prepared hk schedule, prepare_exact hk schedule, (divergence_iff ha hl).mpr hD⟩

/-- D policy adequacy is consumed separately, at precisely the SAME native history/token/store. -/
theorem policy_divergence_iff {k : Nat} {host : NativeHost k} {R : Policy k} {D : Fin k → NativeStore k → Prop}
    {hk : Bound k} {schedule : List (Fin k)} (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule)
    (hD : DivergenceAdequate host R D hk schedule) :
    Diverges host (NoStart.initial (prepared hk schedule)) ↔
      ∃ i remaining p s, History R hk schedule (i :: remaining) p s ∧ D i s := by
  rw [divergence_iff ha hl]
  constructor
  · rintro ⟨i, remaining, p, s, hh, hd⟩
    exact ⟨i, remaining, p, s, hh, (hD _ _ _ _ hh).mp hd⟩
  · rintro ⟨i, remaining, p, s, hh, hd⟩
    exact ⟨i, remaining, p, s, hh, (hD _ _ _ _ hh).mpr hd⟩

/-- Global exclusion uses the actual InfiniteTrace classifier, never finite impossibility or local blocking. -/
theorem no_divergence {k : Nat} {host : NativeHost k} {R : Policy k} {hk : Bound k} {schedule : List (Fin k)}
    (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule) (hD : ¬ ReachedD host R hk schedule) :
    ¬ Diverges host (NoStart.initial (prepared hk schedule)) := fun h => hD ((divergence_iff ha hl).mp h)
end Silmaril.Wasm.V1.SOS.ImportFamilyNativeTraces.Proofs
