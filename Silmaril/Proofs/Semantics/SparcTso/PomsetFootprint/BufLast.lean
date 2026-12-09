module

public import Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint.BufCount

/-!
# Proofs: the value held in `τ(x̄)` (Prop. 3.15(3)/(4), value part)

If `τ(x̄) = w_{n+1}` for `(σ, τ) ∈ ⟦P⟧_Λ`, then `w` is the value of the last buffer
write to `x` in `Λ`, or, when `Λ` has none, `σ(x̄) = w_{m+1}`.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint

open Silmaril.Semantics Silmaril.Semantics.SparcTso Pomset BState Footstep

universe u v w

variable {Loc : Type v} {Val : Type w} [DecidableEq Loc]

theorem lastBufWrite_append {P : Pomset.{u} (Act Loc Val)} (A B : List (Slot P)) (x : Loc) :
    lastBufWrite (A ++ B) x = (lastBufWrite B x).or (lastBufWrite A x) := by
  unfold lastBufWrite
  rw [List.filterMap_append]
  cases h : (B.filterMap (Slot.bufWriteVal x)) using List.reverseRecOn with
  | nil => simp
  | append_singleton l a _ => simp [List.getLast?_append]

theorem lastBufWrite_map_lift {P : Pomset.{u} (Act Loc Val)} (D : P.E → Prop)
    (Λ : List (Slot (P.induced D))) (x : Loc) :
    lastBufWrite (Λ.map (Slot.lift D)) x = lastBufWrite Λ x := by
  unfold lastBufWrite
  rw [List.filterMap_map]
  congr 1
  refine List.filterMap_congr fun y _ => ?_
  rcases y with a | w <;> rfl

theorem lastBufWrite_map_inr {P : Pomset.{u} (Act Loc Val)} (L : List (Loc × Val)) (x : Loc) :
    lastBufWrite (L.map (Sum.inr : Loc × Val → Slot P)) x = none := by
  unfold lastBufWrite
  rw [List.filterMap_map]
  have : L.filterMap (Slot.bufWriteVal x ∘ (Sum.inr : Loc × Val → Slot P)) = [] := by
    rw [List.filterMap_eq_nil_iff]; intro a _; rfl
  rw [this]; rfl

theorem lastBufWrite_eq_none {P : Pomset.{u} (Act Loc Val)} (Λ : List (Slot P)) (x : Loc)
    (h : ∀ a v, P.label a ≠ .bufWrite x v) : lastBufWrite Λ x = none := by
  unfold lastBufWrite
  have : Λ.filterMap (Slot.bufWriteVal x) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro y _
    rcases y with a | w
    · show (P.label a).bufWriteVal x = none
      cases hl : P.label a with
      | bufWrite y v =>
        by_cases hy : y = x
        · subst hy; exact absurd hl (h a v)
        · simp [Act.bufWriteVal, hy]
      | _ => rfl
    · rfl
  rw [this]; rfl

theorem fp_buf_last {P : Pomset.{u} (Act Loc Val)} {Λ : List (Slot P)} {s : Footstep Loc Val}
    (h : FP P Λ s) (x : Loc) {w : Val} {n : ℕ} (hτ : s.2 (.buf x) = some (.succ w n)) :
    lastBufWrite Λ x = some w ∨
      (lastBufWrite Λ x = none ∧ ∃ m, s.1 (.buf x) = some (.succ w m)) := by
  induction h generalizing n with
  | act P e he L₁ L₂ s hs =>
    obtain ⟨_, ⟨a, ha, f, hf, -, rfl⟩, c, hc, -, rfl⟩ := hs
    obtain ⟨r₁, r₂⟩ := env_right_buf hc (a.seq f) x
    obtain ⟨l₁, l₂⟩ := env_left_buf ha f x
    rw [r₂, l₂] at hτ
    rw [r₁, l₁]
    have hl : lastBufWrite (L₁.map Sum.inr ++ (Sum.inl e : Slot P) :: L₂.map Sum.inr) x =
        (P.label e).bufWriteVal x := by
      rw [lastBufWrite_append, ← List.singleton_append, lastBufWrite_append,
        lastBufWrite_map_inr, lastBufWrite_map_inr]
      simp only [Option.none_or, Option.or_none]
      unfold lastBufWrite
      simp only [List.filterMap_cons, List.filterMap_nil]
      change (match (P.label e).bufWriteVal x with
        | none => []
        | some b => [b]).getLast? = _
      cases (P.label e).bufWriteVal x <;> rfl
    rw [hl]
    generalize P.label e = act at hf
    cases act with
    | read y v => rcases hf with rfl | ⟨k, rfl⟩ <;> simp [BState.empty] at hτ
    | skip => obtain rfl := hf; simp [BState.empty] at hτ
    | bufWrite y v =>
      obtain ⟨v', k, rfl⟩ := hf
      by_cases hy : x = y
      · subst hy
        simp only [bf, ite_true, Option.some.injEq, BEntry.mk] at hτ
        cases hτ
        left; simp [Act.bufWriteVal]
      · simp [bf, hy] at hτ
    | write y v =>
      obtain ⟨v', v'', k, rfl⟩ := hf
      by_cases hy : x = y
      · subst hy
        simp only [BState.union, gl, bf, ite_true, Option.none_or] at hτ ⊢
        cases k with
        | zero => simp [BEntry.mk] at hτ
        | succ k =>
          simp only [BEntry.mk, Option.some.injEq, BEntry.succ.injEq] at hτ
          obtain ⟨rfl, -⟩ := hτ
          right; exact ⟨rfl, k + 1, rfl⟩
      · simp [BState.union, gl, bf, hy] at hτ
  | seq P D _ Λ₁ Λ₂ t₁ t₂ h₁ h₂ ok ih₁ ih₂ =>
    rw [lastBufWrite_append, lastBufWrite_map_lift, lastBufWrite_map_lift]
    rw [seq_snd_apply] at hτ
    rw [seq_fst_apply]
    have okx := ok (.buf x)
    rw [BState.upd_apply] at okx
    have none_of : ∀ (Q : Pomset.{u} (Act Loc Val)) (M : List (Slot Q)) (t : Footstep Loc Val),
        FP Q M t → t.2 (.buf x) = none → lastBufWrite M x = none := by
      intro Q M t f ht
      refine lastBufWrite_eq_none M x fun a v hv => ?_
      have := ((fp_buf_facts f x).1).2 ⟨a, v, Or.inr hv⟩
      rw [ht] at this; simp at this
    cases h₂' : t₂.2 (.buf x) with
    | some c =>
      rw [h₂'] at hτ
      simp only [Option.some_or, Option.some.injEq] at hτ
      subst hτ
      rcases ih₂ h₂' with h | ⟨hn₂, m, hσ₂⟩
      · left; rw [h]; rfl
      · rw [hn₂, Option.none_or]
        cases h₁' : t₁.2 (.buf x) with
        | some c₁ =>
          have : c₁ = .succ w m := okx c₁ _ (by simp [h₁']) hσ₂
          subst this
          rcases ih₁ h₁' with h | ⟨hn₁, m', hσ₁⟩
          · exact Or.inl h
          · right; refine ⟨hn₁, m', ?_⟩; rw [hσ₁]; rfl
        | none =>
          rw [none_of _ _ _ h₁ h₁']
          right; refine ⟨rfl, ?_⟩
          cases h₁σ : t₁.1 (.buf x) with
          | some c₁ =>
            have : c₁ = .succ w m := okx c₁ _ (by simp [h₁', h₁σ]) hσ₂
            subst this
            exact ⟨m, rfl⟩
          | none => exact ⟨m, by simp [hσ₂]⟩
    | none =>
      rw [h₂', Option.none_or] at hτ
      rw [none_of _ _ _ h₂ h₂', Option.none_or]
      rcases ih₁ hτ with h | ⟨hn₁, m, hσ₁⟩
      · exact Or.inl h
      · right; refine ⟨hn₁, m, ?_⟩; rw [hσ₁]; rfl
  | par P D _ Λ t₁ t₂ _ _ _ z₁' _ z₂' _ _ =>
    have := BState.zeta_union z₁' z₂' x _ hτ
    cases this

end Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint
