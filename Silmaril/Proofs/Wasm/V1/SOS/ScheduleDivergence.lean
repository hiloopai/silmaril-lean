module
public import Silmaril.Wasm.V1.SOS.ScheduleDivergence.Defs
import Silmaril.Proofs.Wasm.V1.SOS.ScheduleDivergenceRank
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ScheduleDivergence.Proofs
open Silmaril.Wasm.Execution.Core CallSchedule
variable {host : HostSemantics Bool} {R : Replies} {D : Bool → Store Bool → Prop} {schedule : List Bool}

theorem reached_site (ha : Adequate host R schedule) (hl : Lookup R schedule)
    {b : Bool} {remaining : List Bool} {p : Values} {s : Store Bool}
    (hp : History R schedule (b :: remaining) p s) : Steps .spec host (entry schedule) (parked b remaining p s) :=
  (entry_prefix schedule host).trans ((history_reached ha hl hp).trans (Relation.ReflTransGen.single
    (call_continuation_step b s (coreValues p) (calls remaining) (hl _ _ _ _ hp))))

theorem site_divergence (hl : Lookup R schedule) (hd : DivergenceAdequate host R D schedule)
    {b : Bool} {remaining : List Bool} {p : Values} {s : Store Bool}
    (hp : History R schedule (b :: remaining) p s) (hD : D b s) :
    Diverges .spec host (parked b remaining p s) :=
  ⟨fun _ => parked b remaining p s, rfl, fun _ =>
    SequentialRaw.generic_host_div s frame (coreValues p) (calls remaining) (slot b) b
      (hl _ _ _ _ hp) ((hd _ _ _ _ hp).mpr hD)⟩

theorem entry_body_divergence_iff : Diverges .spec host (entry schedule) ↔ Diverges .spec host (body schedule [] (store schedule)) := by
  constructor
  · intro h
    obtain ⟨c, hc, ht⟩ := h.unfold
    rw [start_inv schedule hc] at ht
    obtain ⟨c, hc, ht⟩ := ht.unfold
    rw [invoke_inv schedule hc] at ht
    exact ht
  · exact InfiniteTrace.of_steps (entry_prefix schedule host)

theorem divergence_iff (ha : Adequate host R schedule) (hl : Lookup R schedule) (hd : DivergenceAdequate host R D schedule) :
    Diverges .spec host (entry schedule) ↔ ReachedD R D schedule := by
  constructor
  · intro h
    by_contra hn
    exact no_divergence ha hl hd hn (a := .body schedule [] (store schedule)) .initial (entry_body_divergence_iff.mp h)
  · rintro ⟨b, remaining, p, s, hp, hD⟩
    exact InfiniteTrace.of_steps (reached_site ha hl hp) (site_divergence hl hd hp hD)

theorem instantiated_divergence_iff (ha : Adequate host R schedule) (hl : Lookup R schedule) (hd : DivergenceAdequate host R D schedule)
    {c : Config Bool} (hc : Instantiate .spec host (input.mapCode V1.Func.toLime).toCore (source schedule) [.func 0, .func 1] c) :
    Diverges .spec host c ↔ ReachedD R D schedule := by
  rw [instantiate_inv schedule hc]
  exact divergence_iff ha hl hd

theorem behaviour_iff (ha : Adequate host R schedule) (hl : Lookup R schedule) (hd : DivergenceAdequate host R D schedule)
    (b : Behaviour Val) :
    b ∈ behavioursOf .spec host (entry schedule) ↔
      (∃ t r, Outcome R schedule t r ∧ CallerStart.VoidResult r ∧ b = r.toCore.toBehaviour) ∨
      (b = .diverges ∧ ReachedD R D schedule) := by
  constructor
  · rintro (⟨d, res, hs, hc, hb⟩ | ⟨hb, hdiv⟩)
    · obtain ⟨t, r, hr, hv, _, rfl⟩ := (finishes_iff ha hl d res).mp ⟨hs, hc⟩
      exact .inl ⟨t, r, hr, hv, hb⟩
    · exact .inr ⟨hb, (divergence_iff ha hl hd).mp hdiv⟩
  · rintro (⟨t, r, hr, hv, rfl⟩ | ⟨rfl, hdiv⟩)
    · have hf := (finishes_iff ha hl _ _).mpr ⟨t, r, hr, hv, rfl, rfl⟩
      exact mem_behavioursOf hf.1 hf.2
    · exact .inr ⟨rfl, (divergence_iff ha hl hd).mpr hdiv⟩

theorem behaviour_cases (ha : Adequate host R schedule) (hl : Lookup R schedule) (hd : DivergenceAdequate host R D schedule)
    (b : Behaviour Val) :
    b ∈ behavioursOf .spec host (entry schedule) ↔
      ((∃ t, Outcome R schedule t .trap) ∧ b = .traps) ∨
      ((∃ t, Outcome R schedule t (.values [])) ∧ b = .returns []) ∨
      (ReachedD R D schedule ∧ b = .diverges) := by
  rw [behaviour_iff ha hl hd b]
  constructor
  · rintro (⟨t, r, hr, hv, hb⟩ | ⟨hb, hD⟩)
    · cases r with
      | trap => exact .inl ⟨⟨t, hr⟩, hb⟩
      | values p =>
        change p = [] at hv
        subst p
        exact .inr (.inl ⟨⟨t, hr⟩, hb⟩)
    · exact .inr (.inr ⟨hD, hb⟩)
  · rintro (⟨⟨t, ht⟩, rfl⟩ | ⟨⟨t, ht⟩, rfl⟩ | ⟨hD, rfl⟩)
    · exact .inl ⟨t, .trap, ht, trivial, rfl⟩
    · exact .inl ⟨t, .values [], ht, rfl, rfl⟩
    · exact .inr ⟨rfl, hD⟩

theorem instantiated_behaviours (ha : Adequate host R schedule) (hl : Lookup R schedule) (hd : DivergenceAdequate host R D schedule)
    {c : Config Bool} (hc : Instantiate .spec host (input.mapCode V1.Func.toLime).toCore (source schedule) [.func 0, .func 1] c)
    (b : Behaviour Val) :
    b ∈ behavioursOf .spec host c ↔
      ((∃ t, Outcome R schedule t .trap) ∧ b = .traps) ∨
      ((∃ t, Outcome R schedule t (.values [])) ∧ b = .returns []) ∨
      (ReachedD R D schedule ∧ b = .diverges) := by
  rw [instantiate_inv schedule hc]
  exact behaviour_cases ha hl hd b

theorem observations (ha : Adequate host R schedule) (hl : Lookup R schedule) (hd : DivergenceAdequate host R D schedule) :
    behavioursOf .spec host (entry schedule) = {b |
      ((∃ t, Outcome R schedule t .trap) ∧ b = .traps) ∨
      ((∃ t, Outcome R schedule t (.values [])) ∧ b = .returns []) ∨
      (ReachedD R D schedule ∧ b = .diverges)} := Set.ext (behaviour_cases ha hl hd)
theorem instantiated_observations (ha : Adequate host R schedule) (hl : Lookup R schedule) (hd : DivergenceAdequate host R D schedule)
    {c : Config Bool} (hc : Instantiate .spec host (input.mapCode V1.Func.toLime).toCore (source schedule) [.func 0, .func 1] c) :
    behavioursOf .spec host c = {b |
      ((∃ t, Outcome R schedule t .trap) ∧ b = .traps) ∨
      ((∃ t, Outcome R schedule t (.values [])) ∧ b = .returns []) ∨
      (ReachedD R D schedule ∧ b = .diverges)} := by
  rw [instantiate_inv schedule hc]
  exact observations ha hl hd
end Silmaril.Wasm.V1.SOS.ScheduleDivergence.Proofs
