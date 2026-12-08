module
public import Silmaril.Wasm.V1.SOS.ImportFamilyDivergence.Defs
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyDivergence.Rank
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamilyDivergence.Proofs
open Silmaril.Wasm.Execution.Core ImportFamily ImportFamilyFinite
variable {k : Nat} {host : HostSemantics (Fin k)} {R : CoreReplies k} {D : Fin k → Store (Fin k) → Prop}
variable {hk : Bound k} {schedule : List (Fin k)}

theorem reached_site (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule)
    {i : Fin k} {remaining : List (Fin k)} {p : Values} {s : Store (Fin k)}
    (hp : History R hk schedule (i :: remaining) p s) : Steps .spec host (entry hk schedule) (parked hk i remaining p s) :=
  (history_reached ha hl hp).trans (Relation.ReflTransGen.single
    (call_continuation_step hk i s (CallSchedule.coreValues p) (calls hk remaining) (hl _ _ _ _ hp)))

/-- Independent positive direction: an actual host-D self-step gives the infinite suffix. -/
theorem site_divergence (hl : Lookup R hk schedule) (hd : DivergenceAdequate host R D hk schedule)
    {i : Fin k} {remaining : List (Fin k)} {p : Values} {s : Store (Fin k)}
    (hp : History R hk schedule (i :: remaining) p s) (hD : D i s) : Diverges .spec host (parked hk i remaining p s) :=
  ⟨fun _ => parked hk i remaining p s, rfl, fun _ =>
    SequentialRaw.generic_host_div s (frame k) (CallSchedule.coreValues p) (calls hk remaining) i.val i
      (hl _ _ _ _ hp) ((hd _ _ _ _ hp).mpr hD)⟩

theorem divergence_iff (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule)
    (hd : DivergenceAdequate host R D hk schedule) : Diverges .spec host (entry hk schedule) ↔ ReachedD R D hk schedule := by
  constructor
  · intro h
    by_contra hn
    exact no_divergence ha hl hd hn (a := .entry) trivial h
  · rintro ⟨i, remaining, p, s, hp, hD⟩
    exact InfiniteTrace.of_steps (reached_site ha hl hp) (site_divergence hl hd hp hD)

theorem admitted_divergence_iff (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule)
    (hd : DivergenceAdequate host R D hk schedule) {c : Config (Fin k)}
    (hi : Instantiate .spec host ((input k).mapCode V1.Func.toLime).toCore (source hk schedule) (coreSupplied k) c) :
    Diverges .spec host c ↔ ReachedD R D hk schedule := by
  rw [instantiate_inv hk schedule hi]
  exact divergence_iff ha hl hd

/-- Existing Core may observer; finite classification and infinite proof stay independent. -/
theorem behaviour_iff (ha : Adequate host R hk schedule) (hl : Lookup R hk schedule)
    (hd : DivergenceAdequate host R D hk schedule) {c : Config (Fin k)}
    (hi : Instantiate .spec host ((input k).mapCode V1.Func.toLime).toCore (source hk schedule) (coreSupplied k) c)
    (b : Behaviour Val) : b ∈ behavioursOf .spec host c ↔
      (∃ t r, Outcome R schedule (store hk schedule) t r ∧ CallerStart.VoidResult r ∧ b = r.toCore.toBehaviour) ∨
      (b = .diverges ∧ ReachedD R D hk schedule) := by
  constructor
  · rintro (⟨d, res, hs, hc, hb⟩ | ⟨hb, hdiv⟩)
    · obtain ⟨t, r, hr, hv, _, rfl⟩ := (admitted_finishes_iff ha hl hi d res).mp ⟨hs, hc⟩
      exact .inl ⟨t, r, hr, hv, hb⟩
    · exact .inr ⟨hb, (admitted_divergence_iff ha hl hd hi).mp hdiv⟩
  · rintro (⟨t, r, hr, hv, rfl⟩ | ⟨rfl, hD⟩)
    · have hf := (admitted_finishes_iff ha hl hi _ _).mpr ⟨t, r, hr, hv, rfl, rfl⟩
      exact mem_behavioursOf hf.1 hf.2
    · exact .inr ⟨rfl, (admitted_divergence_iff ha hl hd hi).mpr hD⟩
end Silmaril.Wasm.V1.SOS.ImportFamilyDivergence.Proofs
