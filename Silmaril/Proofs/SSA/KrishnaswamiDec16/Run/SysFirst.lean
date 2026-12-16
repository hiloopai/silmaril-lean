module

public import Silmaril.SSA.KrishnaswamiDec16.Run.SysFirst.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/SysFirst.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

namespace Sys3

variable {St : Type*} (W : Sys3 St)

variable {W}

theorem proof_reach_first {s w : St} (h : W.joined.Reach s w) :
    W.alone.Reach s w ∨ ∃ s₁ s₂, W.alone.Reach s s₁ ∧ W.b s₁ s₂ ∧ W.joined.Reach s₂ w := by
  induction h with
  | refl => exact Or.inl (Sys.Reach.refl s)
  | @tail x y _ ht ih =>
    rcases ih with ih | ⟨s₁, s₂, h1, h2, h3⟩
    · rcases ht with (ha | hb) | ⟨acc, hm⟩
      · exact Or.inl (ih.trans (Sys.Reach.step (S := W.alone) ha))
      · exact Or.inr ⟨x, y, ih, hb, Sys.Reach.refl y⟩
      · exact Or.inl (ih.trans (Sys.Reach.move (S := W.alone) hm))
    · exact Or.inr ⟨s₁, s₂, h1, h2, h3.tail ht⟩

theorem proof_div_first {s : St} (h : W.joined.Div s) :
    W.alone.Div s ∨ ∃ s₁, W.alone.SReach s s₁ ∧
      (W.bot₂ s₁ ∨ ∃ s₂, W.b s₁ s₂ ∧ W.joined.Div s₂) := by
  by_cases hex : ∃ s₁, W.alone.SReach s s₁ ∧ (W.bot₂ s₁ ∨ ∃ s₂, W.b s₁ s₂ ∧ W.joined.Div s₂)
  · exact Or.inr hex
  · refine Or.inl ⟨fun x => W.joined.Div x ∧ W.alone.SReach s x,
      ⟨h, Relation.ReflTransGen.refl⟩, ?_⟩
    rintro x ⟨hd, hr⟩
    rcases hd.unfold with (hb | hb) | ⟨x', ha | hb, hd'⟩
    · exact Or.inl hb
    · exact (hex ⟨x, hr, Or.inl hb⟩).elim
    · exact Or.inr ⟨x', ha, hd', hr.tail ha⟩
    · exact (hex ⟨x, hr, Or.inr ⟨x', hb, hd'⟩⟩).elim

theorem proof_inf_first {s : St} (h : W.joined.Inf s) :
    W.alone.Inf s ∨ ∃ s₁ s₂, W.alone.Reach s s₁ ∧ W.b s₁ s₂ ∧ W.joined.Inf s₂ := by
  by_cases hex : ∃ s₁ s₂, W.alone.Reach s s₁ ∧ W.b s₁ s₂ ∧ W.joined.Inf s₂
  · exact Or.inr hex
  · refine Or.inl ⟨fun x => W.joined.Inf x ∧ W.alone.Reach s x, ⟨h, Sys.Reach.refl s⟩, ?_⟩
    rintro x ⟨hi, hr⟩
    obtain ⟨x₁, x₂, h1, h2, h3⟩ := hi.unfold
    rcases proof_reach_first h1 with h1' | ⟨y₁, y₂, hy₁, hy₂, hy₃⟩
    · exact ⟨x₁, x₂, h1', h2, h3, (hr.trans h1').trans (Sys.Reach.move (S := W.alone) h2)⟩
    · exact (hex ⟨y₁, y₂, hr.trans hy₁, hy₂,
        Sys.Inf.of_reach (hy₃.trans (Sys.Reach.move (S := W.joined) h2)) h3⟩).elim

theorem proof_fin_first {Φ : St → Prop} {d : Bool} {s : St}
    (hbot : d = true → ∀ s₁, W.alone.Reach s s₁ → ¬ W.bot₂ s₁)
    (hΦ : d = true → ∀ x y, W.a x y ∨ W.b x y → Φ x → Φ y) (h : W.joined.Fin Φ d s) :
    W.alone.Fin Φ d s ∨ ∃ s₁ s₂, W.alone.Reach s s₁ ∧ W.b s₁ s₂ ∧ W.joined.Fin Φ d s₂ := by
  obtain ⟨w, hw, h1, hd⟩ := h
  rcases proof_reach_first hw with hw' | ⟨s₁, s₂, h2, h3, h4⟩
  · cases d with
    | false => exact Or.inl ⟨w, hw', h1, fun e => by cases e⟩
    | true =>
      -- the steps of the first kind keep `Φ`
      have hkeep : ∀ y, W.alone.SReach w y → Φ y := fun y hy => by
        induction hy with
        | refl => exact h1
        | tail _ ht ih => exact hΦ rfl _ _ (Or.inl ht) ih
      rcases proof_div_first (hd rfl) with hd' | ⟨y₁, hy₁, hb | ⟨y₂, hy₂, hd₂⟩⟩
      · exact Or.inl ⟨w, hw', h1, fun _ => hd'⟩
      · exact (hbot rfl y₁ (hw'.trans hy₁.reach) hb).elim
      · exact Or.inr ⟨y₁, y₂, hw'.trans hy₁.reach, hy₂, y₂, Sys.Reach.refl y₂,
          hΦ rfl _ _ (Or.inr hy₂) (hkeep y₁ hy₁), fun _ => hd₂⟩
  · exact Or.inr ⟨s₁, s₂, h2, h3, w, h4, h1, hd⟩

end Sys3

end SSA
