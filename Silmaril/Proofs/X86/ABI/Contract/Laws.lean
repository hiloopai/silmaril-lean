module

public import Silmaril.X86.ABI.Contract.Defs

public section

namespace Silmaril.Proofs.X86.ABI.Contract

open Silmaril.X86.ABI

variable {R α : Type} {width : R → Nat}

theorem span_overlaps {m n : Nat} (s : Span m) (t : Span n) :
    s.Overlaps t ↔ ∃ i, s.Contains i ∧ t.Contains i := by
  unfold Span.Overlaps Span.Contains
  constructor
  · intro h
    exact ⟨max s.base t.base, by omega, by omega⟩
  · rintro ⟨i, hs, ht⟩
    omega

theorem reg_overlaps (s t : RegRange width) :
    s.Overlaps t ↔ ∃ r i, s.Contains r i ∧ t.Contains r i := by
  rw [RegRange.Overlaps, span_overlaps]
  constructor
  · rintro ⟨h, i, hs, ht⟩
    exact ⟨t.reg, i, ⟨h, hs⟩, ⟨rfl, ht⟩⟩
  · rintro ⟨r, i, ⟨hs, hi⟩, ⟨ht, hj⟩⟩
    exact ⟨hs.trans ht.symm, i, hi, hj⟩

theorem refines_trans {s t u : Ranges α} (h : s.Refines t) (k : t.Refines u) :
    s.Refines u := by
  refine ⟨fun _ hx => h.1 (k.1 hx), fun hu => ?_⟩
  obtain ⟨ht, htu⟩ := k.2 hu
  obtain ⟨hs, hst⟩ := h.2 ht
  exact ⟨hs, fun _ hx => htu (hst hx)⟩

theorem refines_append {s t s' t' : Ranges α} (h : s.Refines s') (k : t.Refines t') :
    (s.append t).Refines (s'.append t') := by
  have union {a b c d : List α} (h₁ : a ⊆ b) (h₂ : c ⊆ d) : a ++ c ⊆ b ++ d := by
    intro x hx
    simpa only [List.mem_append] using (List.mem_append.mp hx).imp (fun ha => h₁ ha) (fun hc => h₂ hc)
  refine ⟨union h.1 k.1, fun hc => ?_⟩
  simp only [Ranges.append, Bool.and_eq_true] at hc ⊢
  obtain ⟨hs, hss⟩ := h.2 hc.1
  obtain ⟨ht, htt⟩ := k.2 hc.2
  exact ⟨⟨hs, ht⟩, union hss htt⟩

theorem test_true (s : Ranges α) (p : α → Bool) :
    s.test p = some true ↔ ∃ x ∈ s.known, p x = true := by
  unfold Ranges.test
  rw [← List.any_eq_true]
  cases s.known.any p <;> cases s.complete <;> simp

theorem test_false (s : Ranges α) (p : α → Bool) :
    s.test p = some false ↔ s.complete = true ∧ ∀ x ∈ s.known, p x = false := by
  unfold Ranges.test
  simp only [← Bool.not_eq_true]
  rw [← List.any_eq_false]
  cases s.known.any p <;> cases s.complete <;> simp

theorem test_refines {s t : Ranges α} (h : s.Refines t) (p : α → Bool) {b : Bool}
    (ht : t.test p = some b) : s.test p = some b := by
  cases b
  · obtain ⟨hc, hk⟩ := (test_false t p).mp ht
    obtain ⟨hs, hst⟩ := h.2 hc
    exact (test_false s p).mpr ⟨hs, fun x hx => hk x (hst hx)⟩
  · obtain ⟨x, hx, hp⟩ := (test_true t p).mp ht
    exact (test_true s p).mpr ⟨x, h.1 hx, hp⟩

variable {I B A B' A' : Type} (c : Contract I B A width)

theorem via_relates (before : B' → B → Prop) (after : A' → A → Prop)
    (i : I) (b : B') (x : c.Arguments i) (a : A') (y : c.ReturnValue i) :
    (c.via before after).Relates i b x a y ↔
      ∃ s t, before b s ∧ after a t ∧ c.Relates i s x t y := by
  constructor
  · rintro ⟨⟨s, k⟩, ⟨hb, hx⟩, t, ha, hy⟩
    exact ⟨s, t, hb, ha, k, hx, hy⟩
  · rintro ⟨s, t, hb, ha, k, hx, hy⟩
    exact ⟨(s, k), ⟨hb, hx⟩, t, ha, hy⟩

end Silmaril.Proofs.X86.ABI.Contract
