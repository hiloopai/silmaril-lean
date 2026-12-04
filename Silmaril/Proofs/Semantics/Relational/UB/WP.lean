module

public import Silmaril.Semantics.Relational.UB.WP.Defs
public import Silmaril.Semantics.Relational.UB.Bind.Thms

public section

namespace Silmaril.Proofs.Relational.UB.Catastrophic

open Silmaril.Relational.UB Silmaril.Relational.UB.Catastrophic

variable {α β : Type*} {Q R : α → Prop}

theorem wp_iff (x : Catastrophic α) : wp Q x ↔ x ≠ ⊤ ∧ ∀ a ∈ x.forget, Q a := by
  cases x using WithTop.recTopCoe with
  | top => exact iff_of_false id fun h => h.1 rfl
  | coe s => exact (and_iff_right WithTop.coe_ne_top).symm

theorem wp_of_le {x y : Catastrophic α} (refine : x ≤ y) (h : wp Q y) : wp Q x := by
  rw [wp_iff] at h ⊢
  have := Catastrophic.le_iff.mp refine
  exact ⟨fun e => h.1 (this.2 e), fun a ha => h.2 a (this.1 ha)⟩

theorem wp_bind (x : Catastrophic α) (k : α → Catastrophic β) (Q : β → Prop) :
    wp Q (bind x k) ↔ wp (fun a => wp Q (k a)) x := by
  by_cases t : bind x k = ⊤
  · rw [t]
    refine iff_of_false id fun h => ?_
    rcases (bind_eq_top_iff x k).mp t with e | ⟨a, ha, e⟩
    · exact ((wp_iff x).mp h).1 e
    · exact ((wp_iff (k a)).mp (((wp_iff x).mp h).2 a ha)).1 e
  · have hx : x ≠ ⊤ := fun e => t (by rw [e]; rfl)
    have hk : ∀ a ∈ x.forget, k a ≠ ⊤ := fun a ha e =>
      t ((bind_eq_top_iff x k).mpr (Or.inr ⟨a, ha, e⟩))
    rw [wp_iff, wp_iff, forget_bind_of_ne_top t]
    simp only [Set.mem_iUnion, ne_eq, t, not_false_eq_true, true_and, hx]
    constructor
    · intro h a ha
      exact (wp_iff _).mpr ⟨hk a ha, fun b hb => h b ⟨a, ha, hb⟩⟩
    · rintro h b ⟨a, ha, hb⟩
      exact ((wp_iff _).mp (h a ha)).2 b hb

theorem nonemptyWp_iff_wp_and_ne_bot (x : Catastrophic α) : nonemptyWp Q x ↔ wp Q x ∧ x ≠ ⊥ := by
  cases x using WithTop.recTopCoe with
  | top => exact iff_of_false id fun h => h.1
  | coe s =>
    change s.Nonempty ∧ _ ↔ _ ∧ (s : Catastrophic α) ≠ ((∅ : Set α) : Catastrophic α)
    rw [Ne, WithTop.coe_inj, ← Ne, ← Set.nonempty_iff_ne_empty, and_comm]
    exact Iff.rfl

theorem nonemptyWp_mono {x : Catastrophic α} (h : ∀ a, Q a → R a) (m : nonemptyWp Q x) : nonemptyWp R x := by
  rw [nonemptyWp_iff_wp_and_ne_bot] at m ⊢
  rw [wp_iff] at m ⊢
  exact ⟨⟨m.1.1, fun a ha => h a (m.1.2 a ha)⟩, m.2⟩

private theorem ne_bot_iff_nonempty (x : Catastrophic α) (hx : x ≠ ⊤) :
    x ≠ ⊥ ↔ x.forget.Nonempty := by
  cases x using WithTop.recTopCoe with
  | top => exact absurd rfl hx
  | coe s =>
    change (s : Catastrophic α) ≠ ((∅ : Set α) : Catastrophic α) ↔ s.Nonempty
    rw [Ne, WithTop.coe_inj, ← Ne, ← Set.nonempty_iff_ne_empty]

theorem nonemptyWp_bind_iff (x : Catastrophic α) (k : α → Catastrophic β) (Q : β → Prop) :
    nonemptyWp Q (bind x k) ↔
      wp (fun a => wp Q (k a)) x ∧ ∃ a ∈ x.forget, (k a).forget.Nonempty := by
  rw [nonemptyWp_iff_wp_and_ne_bot, wp_bind]
  refine and_congr_right fun h => ?_
  have t : bind x k ≠ ⊤ := fun e => by
    rw [← wp_bind, e] at h; exact h
  rw [ne_bot_iff_nonempty _ t, forget_bind_of_ne_top t]
  simp only [Set.nonempty_iUnion, exists_prop]

theorem nonemptyWp_bind_of_staged {x : Catastrophic α} {k : α → Catastrophic β} {Q : β → Prop}
    (h : stagedNonemptyWp Q x k) : nonemptyWp Q (bind x k) := by
  rw [stagedNonemptyWp, nonemptyWp_iff_wp_and_ne_bot] at h
  have hw := h.1
  rw [wp_iff] at hw
  obtain ⟨a, ha⟩ := (ne_bot_iff_nonempty x hw.1).mp h.2
  have ka := (nonemptyWp_iff_wp_and_ne_bot _).mp (hw.2 a ha)
  have ka_top : k a ≠ ⊤ := ((wp_iff _).mp ka.1).1
  refine (nonemptyWp_bind_iff x k Q).mpr ⟨?_, a, ha, (ne_bot_iff_nonempty _ ka_top).mp ka.2⟩
  exact (wp_iff x).mpr ⟨hw.1, fun b hb => ((nonemptyWp_iff_wp_and_ne_bot _).mp (hw.2 b hb)).1⟩

/-- `true` continues to `()`; `false` reaches a continuation with no result. -/
theorem nonemptyWp_bind_not_staged :
    ∃ (x : Catastrophic Bool) (k : Bool → Catastrophic Unit),
      nonemptyWp (fun _ => True) (bind x k) ∧ ¬ stagedNonemptyWp (fun _ => True) x k := by
  refine ⟨defined Set.univ, fun b => if b then pure () else ⊥, ?_, fun h => ?_⟩
  · refine (nonemptyWp_bind_iff _ _ _).mpr ⟨(wp_iff _).mpr ⟨WithTop.coe_ne_top, fun b _ => ?_⟩,
      true, Set.mem_univ _, ⟨(), rfl⟩⟩
    cases b
    · exact (wp_iff _).mpr ⟨WithTop.coe_ne_top, fun _ _ => trivial⟩
    · exact (wp_iff _).mpr ⟨WithTop.coe_ne_top, fun _ _ => trivial⟩
  · have := h.2 false (Set.mem_univ _)
    exact ((nonemptyWp_iff_wp_and_ne_bot _).mp this).2 rfl

end Silmaril.Proofs.Relational.UB.Catastrophic
