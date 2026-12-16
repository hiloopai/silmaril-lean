module

public import Silmaril.SSA.FairPools.Spin.Defs
import Silmaril.Proofs.SSA.FairPools.Spin.Labels
import Silmaril.Proofs.SSA.FairPools.Spin.Progress

/-! Scheduling available advances separately from blocked probes. -/

public section

namespace SSA.FairPools.Spin.Proofs
open Nom RAModelBridge RAModelBridge.Spin
noncomputable section
variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {root : A} {c : State A X} {i : Thr A} {ℓ : A} {p : Trace root X} {t : ℕ}

theorem offered (h : Eligible root c i) : tag root c i ∈ offers root c := by
  classical
  exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨St.mem_threads.mpr (has_tree h), h⟩, rfl⟩

theorem offered_true : (i,true) ∈ offers root c ↔ ∃ B d, Takes root c i B d := by
  classical
  constructor
  · rintro h
    obtain ⟨j, _, e⟩ := Finset.mem_image.mp h
    obtain ⟨rfl,hv⟩ := Prod.mk.inj e
    exact of_decide_eq_true hv
  · intro h
    simpa [tag, h] using offered (.inl h)

theorem tagged_fair (hs : p.tagged) : p.fair .strong := by
  intro i hi n
  have frequent : ∃ b, Often (fun k => (i,b) ∈ offers root (p.state k)) := by
    by_cases h : Often (fun k => (i,true) ∈ offers root (p.state k))
    · exact ⟨true,h⟩
    unfold Often at h
    push Not at h
    obtain ⟨m,hm⟩ := h
    refine ⟨false, fun t => ?_⟩
    obtain ⟨k,hk,he⟩ := hi (max m t)
    have o := offered he
    cases hb : (tag root (p.state k) i).2
    · exact ⟨k, by omega, hb ▸ o⟩
    · exact (hm k (by omega) (hb ▸ o)).elim
  obtain ⟨b,hb⟩ := frequent
  obtain ⟨k,hk,he⟩ := Scheduled.fair hs (i,b) hb n
  exact ⟨k,hk,congrArg Prod.fst he⟩

theorem latest_takes (hl : p.latest) {k : ℕ}
    (ha : ∃ B d, Takes root (p.state k) (p.pick k) B d) : p.miss k = none := by
  cases h : p.miss k with
  | none => rfl
  | some pair =>
    obtain ⟨ℓ,r⟩ := pair
    have hh := p.tick k
    rw [h] at hh
    have hm := hh.2.2
    obtain ⟨_,_,ht⟩ := ha
    obtain ⟨_,w,_,hn,hw,_⟩ := hm
    have lt := stale hh.2.2 hw (takes_free hn hw ht)
    exact (ne_of_lt lt (hl k ℓ r w h hw)).elim

theorem tagged_advances (hs : p.tagged) (hl : p.latest)
    (h : Often (fun k => ∃ B d, Takes root (p.state k) i B d)) :
    Often (fun k => p.pick k = i ∧ p.miss k = none) := by
  classical
  have available : Often fun k => (i,true) ∈ offers root (p.state k) := by
    intro n
    obtain ⟨k,hk,ha⟩ := h n
    exact ⟨k,hk,offered_true.mpr ha⟩
  intro n
  obtain ⟨k,hk,he⟩ := Scheduled.fair hs (i,true) available n
  obtain ⟨he,ht⟩ := Prod.mk.inj he
  exact ⟨k,hk,he,latest_takes hl (of_decide_eq_true ht)⟩

theorem contended_win (hs : p.tagged) (hl : p.latest)
    (ht : ∀ k, t ≤ k → (∀ j, t ≤ j → j < k → ¬ p.wins i ℓ j) → Waiting (p.state k) i ℓ)
    (ho : Often fun k => Waiting (p.state k) i ℓ → OpenAt (p.state k) ℓ) :
    ∃ k, t ≤ k ∧ p.wins i ℓ k := by
  by_contra hn
  have hx := fun k hk => ht k hk (fun j hj _ hw => hn ⟨j, hj, hw⟩)
  have available : Often (fun k => ∃ B d, Takes root (p.state k) i B d) := by
    intro n
    obtain ⟨k,hk,hok⟩ := ho (max n t)
    have hk' := hx k (by omega)
    exact ⟨k,by omega,ready hk' (hok hk')⟩
  obtain ⟨k,hk,he⟩ := tagged_advances hs hl available t
  exact hn ⟨k,hk,hx k hk,he⟩

end
end SSA.FairPools.Spin.Proofs
