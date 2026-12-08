module
public import Silmaril.Wasm.V1.SOS.CallDivergence.Defs
import Silmaril.Proofs.Wasm.V1.SOS.CallDivergenceRank
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.CallDivergence.Proofs
open Silmaril.Wasm.Execution.Core CallSequence
variable {host : HostSemantics Unit} {R : Replies} {D : Store Unit → Prop} {n : Nat}

theorem reached_site (ha : Adequate host R n) (hl : Lookup R n) {k : Nat} {p : Values} {s : Store Unit}
    (hp : History R n (k + 1) p s) : Steps .spec host (entry n) (parked k p s) :=
  (entry_prefix n host).trans ((history_reached ha hl hp).trans (Relation.ReflTransGen.single
    (call_continuation_step s (coreValues p) (calls k) (hl _ _ _ hp))))

theorem site_divergence (hl : Lookup R n) (hd : DivergenceAdequate host R D n)
    {k : Nat} {p : Values} {s : Store Unit} (hp : History R n (k + 1) p s) (hD : D s) :
    Diverges .spec host (parked k p s) :=
  ⟨fun _ => parked k p s, rfl, fun _ => SequentialRaw.host_continuation_div s (coreValues p) (calls k)
    (hl _ _ _ hp) ((hd k p s hp).mpr hD)⟩

theorem entry_body_divergence_iff : Diverges .spec host (entry n) ↔ Diverges .spec host (body n [] (store n)) := by
  constructor
  · intro h
    obtain ⟨c, hc, ht⟩ := h.unfold
    rw [start_successor n hc] at ht
    obtain ⟨c, hc, ht⟩ := ht.unfold
    rw [invoke_successor n hc] at ht
    exact ht
  · exact InfiniteTrace.of_steps (entry_prefix n host)

theorem divergence_iff (ha : Adequate host R n) (hl : Lookup R n) (hd : DivergenceAdequate host R D n) :
    Diverges .spec host (entry n) ↔ ReachedD R D n := by
  constructor
  · intro h
    by_contra hn
    exact no_divergence ha hl hd hn (a := .body n [] (store n)) .initial (entry_body_divergence_iff.mp h)
  · rintro ⟨k, p, s, hp, hD⟩
    exact InfiniteTrace.of_steps (reached_site ha hl hp) (site_divergence hl hd hp hD)

theorem instantiated_divergence_iff (ha : Adequate host R n) (hl : Lookup R n) (hd : DivergenceAdequate host R D n)
    {c : Config Unit} (hc : Instantiate .spec host HostTransport.coreStore (source n) [.func 0] c) :
    Diverges .spec host c ↔ ReachedD R D n := by
  rw [instantiate_inv n hc]
  exact divergence_iff ha hl hd

theorem behaviour_iff (ha : Adequate host R n) (hl : Lookup R n) (hd : DivergenceAdequate host R D n) (b : Behaviour Val) :
    b ∈ behavioursOf .spec host (entry n) ↔
      (∃ t r, Outcome R n t r ∧ CallerStart.VoidResult r ∧ b = r.toCore.toBehaviour) ∨
      (b = .diverges ∧ ReachedD R D n) := by
  constructor
  · rintro (⟨d, res, hs, hc, hb⟩ | ⟨hb, hdiv⟩)
    · obtain ⟨t, r, hr, hv, _, rfl⟩ := (finishes_iff ha hl d res).mp ⟨hs, hc⟩
      exact .inl ⟨t, r, hr, hv, hb⟩
    · exact .inr ⟨hb, (divergence_iff ha hl hd).mp hdiv⟩
  · rintro (⟨t, r, hr, hv, rfl⟩ | ⟨rfl, hdiv⟩)
    · have hf := (finishes_iff ha hl _ _).mpr ⟨t, r, hr, hv, rfl, rfl⟩
      exact mem_behavioursOf hf.1 hf.2
    · exact .inr ⟨rfl, (divergence_iff ha hl hd).mpr hdiv⟩

theorem behaviour_cases (ha : Adequate host R n) (hl : Lookup R n) (hd : DivergenceAdequate host R D n) (b : Behaviour Val) :
    b ∈ behavioursOf .spec host (entry n) ↔
      ((∃ t, Outcome R n t .trap) ∧ b = .traps) ∨
      ((∃ t, Outcome R n t (.values [])) ∧ b = .returns []) ∨
      (ReachedD R D n ∧ b = .diverges) := by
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

theorem instantiated_behaviours (ha : Adequate host R n) (hl : Lookup R n) (hd : DivergenceAdequate host R D n)
    {c : Config Unit} (hc : Instantiate .spec host HostTransport.coreStore (source n) [.func 0] c) (b : Behaviour Val) :
    b ∈ behavioursOf .spec host c ↔
      ((∃ t, Outcome R n t .trap) ∧ b = .traps) ∨
      ((∃ t, Outcome R n t (.values [])) ∧ b = .returns []) ∨
      (ReachedD R D n ∧ b = .diverges) := by
  rw [instantiate_inv n hc]
  exact behaviour_cases ha hl hd b
theorem observations (ha : Adequate host R n) (hl : Lookup R n) (hd : DivergenceAdequate host R D n) :
    behavioursOf .spec host (entry n) = {b |
      ((∃ t, Outcome R n t .trap) ∧ b = .traps) ∨
      ((∃ t, Outcome R n t (.values [])) ∧ b = .returns []) ∨
      (ReachedD R D n ∧ b = .diverges)} := Set.ext (behaviour_cases ha hl hd)

end Silmaril.Wasm.V1.SOS.CallDivergence.Proofs
