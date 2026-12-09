module

public import Silmaril.Proofs.Semantics.SparcTso.Litmus.Order
public import Silmaril.Semantics.SparcTso.PomsetFootprint.Thms

/-!
# Proofs: reads of a location the pomset never writes

If no event of `P` writes or buffer-writes `y`, a read `y=v` of `P` sees the
environment: in any footstep of `⟦P⟧_Λ` whose requirement holds `ȳ : v₀` (or
nothing), `v` is the last global write to `y` before the read in `Λ`, or there is
none and the requirement holds `y : v`. By induction on Def. 3.4.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Litmus

open Silmaril.Semantics Silmaril.Semantics.SparcTso Pomset BState Footstep
open Silmaril.Proofs.Semantics.SparcTso.Footprint

universe u v w

variable {Loc : Type v} {Val : Type w}

theorem globalWrites_lift {P : Pomset.{u} (Act Loc Val)} (D : P.E → Prop)
    (l : List (Slot (P.induced D))) : globalWrites (l.map (Slot.lift D)) = globalWrites l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases a <;> simp only [globalWrites, List.map_cons, List.filterMap_cons] at ih ⊢ <;>
      rw [ih] <;> rfl

theorem globalWrites_inr {P : Pomset.{u} (Act Loc Val)} (L : List (Loc × Val)) :
    globalWrites (L.map (Sum.inr : Loc × Val → Slot P)) = L := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [globalWrites, List.map_cons, List.filterMap_cons] at ih ⊢
    rw [ih]; rfl

/-- In `L₁;{e};L₂` (foreign writes `Lᵢ`), the only event position is `e`'s. -/
theorem split_single {E : Type*} {W : Type*} {L₁ L₂ : List W} {e r : E}
    {A B : List (E ⊕ W)} (h : L₁.map .inr ++ .inl e :: L₂.map .inr = A ++ .inl r :: B) :
    A = L₁.map .inr := by
  induction L₁ generalizing A with
  | nil =>
    cases A with
    | nil => rfl
    | cons a A =>
      simp only [List.map_nil, List.nil_append, List.cons_append, List.cons.injEq] at h
      have : (Sum.inl r : E ⊕ W) ∈ L₂.map .inr := h.2 ▸ List.mem_append_right _ List.mem_cons_self
      simp at this
  | cons w L₁ ih =>
    cases A with
    | nil => simp at h
    | cons a A =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
      rw [← h.1, ih h.2]; rfl

theorem split_two {α : Type*} {X Y A B : List α} {b : α} (h : X ++ Y = A ++ b :: B) :
    (∃ B₀, X = A ++ b :: B₀) ∨ (∃ c, A = X ++ c ∧ Y = c ++ b :: B) := by
  rcases List.append_eq_append_iff.1 h with ⟨a', h₁, h₂⟩ | ⟨c', h₁, h₂⟩
  · exact Or.inr ⟨a', h₁, h₂⟩
  · cases c' with
    | nil => exact Or.inr ⟨[], by simpa using h₁.symm, by simpa using h₂.symm⟩
    | cons x c' =>
      simp only [List.cons_append, List.cons.injEq] at h₂
      exact Or.inl ⟨c', by rw [h₁, h₂.1]⟩

theorem lift_preimage {P : Pomset.{u} (Act Loc Val)} {S : P.E → Prop}
    {l : List (Slot (P.induced S))} {r : P.E} {A B : List (Slot P)}
    (h : l.map (Slot.lift S) = A ++ .inl r :: B) :
    ∃ (hr : S r) (A₁ B₁ : List (Slot (P.induced S))),
      l = A₁ ++ .inl ⟨r, hr⟩ :: B₁ ∧ A₁.map (Slot.lift S) = A := by
  obtain ⟨A₁, l₂, rfl, hA, hl₂⟩ := List.map_eq_append_iff.1 h
  obtain ⟨x, B₁, rfl, hx, -⟩ := List.map_eq_cons_iff.1 hl₂
  cases x with
  | inl e =>
    obtain ⟨e, he⟩ := e
    simp only [Slot.lift, Sum.inl.injEq] at hx
    subst hx
    exact ⟨he, A₁, B₁, rfl, hA⟩
  | inr w => cases hx

variable [DecidableEq Loc]

/-- Reads of a location that `P` never writes or buffer-writes see the environment. -/
theorem read_sees_env {P : Pomset.{u} (Act Loc Val)} {Λ : List (Slot P)} {s : Footstep Loc Val}
    (h : FP P Λ s) {y : Loc}
    (hP : ∀ e v, P.label e ≠ .write y v ∧ P.label e ≠ .bufWrite y v)
    (hz : ∀ c, s.1 (.buf y) = some c → c = .zero) {r : P.E} {v : Val}
    (hr : P.label r = .read y v) {A B : List (Slot P)} (hΛ : Λ = A ++ .inl r :: B) :
    lastWrite (globalWrites A) y = some v ∨
      (lastWrite (globalWrites A) y = none ∧ s.1 (.glob y) = some v) := by
  induction h generalizing v with
  | act P e he L₁ L₂ s hs =>
    obtain rfl := he r
    rw [split_single hΛ, globalWrites_inr]
    rw [hr, SparcTso.seqFp_assoc] at hs
    exact read_env_at hs hz
  | seq P D hD Λ₁ Λ₂ s₁ s₂ h₁ h₂ ok ih₁ ih₂ =>
    have hP₁ : ∀ (e : (P.induced D).E) v, (P.induced D).label e ≠ .write y v ∧
        (P.induced D).label e ≠ .bufWrite y v := fun e => hP e.1
    have hP₂ : ∀ (e : (P.induced fun e => ¬ D e).E) v,
        (P.induced fun e => ¬ D e).label e ≠ .write y v ∧
        (P.induced fun e => ¬ D e).label e ≠ .bufWrite y v := fun e => hP e.1
    rcases split_two hΛ with ⟨B₀, hl⟩ | ⟨c, hA, hr₂⟩
    · obtain ⟨hrD, A₁, B₁, rfl, rfl⟩ := lift_preimage hl
      have := ih₁ hP₁ (fun c hc => hz c (by simp [Footstep.seq, hc])) (r := ⟨r, hrD⟩) hr rfl
      rw [globalWrites_lift]
      rcases this with h | ⟨hn, hv⟩
      · exact Or.inl h
      · exact Or.inr ⟨hn, by simp [Footstep.seq, hv]⟩
    · obtain ⟨hrD, A₂, B₂, rfl, hA₂⟩ := lift_preimage hr₂
      subst hA₂ hA
      -- `P₁` leaves no buffer entry for `y`
      have hτb : s₁.2 (.buf y) = none := by
        cases hb : s₁.2 (.buf y) with
        | none => rfl
        | some _ =>
          obtain ⟨a, v', ha⟩ := (FP.buf_dom h₁ y).1 (by simp [hb])
          rcases ha with ha | ha
          · exact absurd ha (hP₁ a v').1
          · exact absurd ha (hP₁ a v').2
      have hz₂ : ∀ c, s₂.1 (.buf y) = some c → c = .zero := by
        intro c hc
        cases hb : s₁.1 (.buf y) with
        | none => exact hz c (by simp [Footstep.seq, hb, hτb, hc])
        | some c₁ =>
          have h1 := hz c₁ (by simp [Footstep.seq, hb])
          have := ok (.buf y) c₁ c (by simp [hτb, hb]) hc
          rw [← this, h1]
      have hτ := FP.final_glob h₁ y
      rw [globalWrites_append, globalWrites_lift, globalWrites_lift, lastWrite_append]
      rcases ih₂ hP₂ hz₂ (r := ⟨r, hrD⟩) hr rfl with h | ⟨hn, hv⟩
      · exact Or.inl (by rw [h]; rfl)
      · rw [hn, Option.none_or, ← hτ]
        cases ht : s₁.2 (.glob y) with
        | some u =>
          left
          have := ok (.glob y) u v (by simp [ht]) hv
          rw [this]
        | none =>
          right
          refine ⟨rfl, ?_⟩
          cases hs₁ : s₁.1 (.glob y) with
          | some u =>
            have := ok (.glob y) u v (by simp [ht, hs₁]) hv
            simp [Footstep.seq, hs₁, this]
          | none => simp [Footstep.seq, hs₁, ht, hv]
  | par P D hD Λ s₁ s₂ h₁ h₂ z₁ z₁' z₂ z₂' c c' ih₁ ih₂ =>
    subst hΛ
    by_cases hrD : D r
    · have := ih₁ (fun e => hP e.1) (z₁ y) (r := ⟨r, hrD⟩) hr (A := A.filterMap (Slot.parProj D))
        (B := B.filterMap (Slot.parProj D))
        (by rw [List.filterMap_append, List.filterMap_cons,
          Silmaril.Proofs.Semantics.SparcTso.Execution.parProj_pos hrD])
      rw [globalWrites_parProj] at this
      rcases this with h | ⟨hn, hv⟩
      · exact Or.inl h
      · exact Or.inr ⟨hn, by simp [hv]⟩
    · have := ih₂ (fun e => hP e.1) (z₂ y) (r := ⟨r, hrD⟩) hr (A := A.filterMap (Slot.parProj fun e => ¬ D e))
        (B := B.filterMap (Slot.parProj fun e => ¬ D e))
        (by rw [List.filterMap_append, List.filterMap_cons,
          Silmaril.Proofs.Semantics.SparcTso.Execution.parProj_pos (D := fun e => ¬ D e) hrD])
      rw [globalWrites_parProj] at this
      rcases this with h | ⟨hn, hv⟩
      · exact Or.inl h
      · refine Or.inr ⟨hn, ?_⟩
        cases hs₁ : s₁.1 (.glob y) with
        | some u => simp [hs₁, c (.glob y) u v hs₁ hv]
        | none => simp [hs₁, hv]

end Silmaril.Proofs.Semantics.SparcTso.Litmus
