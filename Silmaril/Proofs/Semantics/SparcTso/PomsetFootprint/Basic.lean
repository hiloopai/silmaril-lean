module

public import Silmaril.Semantics.SparcTso.PomsetFootprint.Defs
public import Silmaril.Semantics.SparcTso.Footprint.Thms

/-!
# Proofs: footprints of pomsets

Only nonempty pomsets have footsteps, a one-event pomset has exactly the
footsteps of the `Act` rule, and every footstep consists of finite states.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint

open Silmaril.Semantics Silmaril.Semantics.SparcTso Pomset BState Footstep

universe u v w

variable {Loc : Type v} {Val : Type w} [DecidableEq Loc]

theorem nonempty {P : Pomset.{u} (Act Loc Val)} {Λ : List (Slot P)} {s : Footstep Loc Val}
    (h : FP P Λ s) : Nonempty P.E := by
  induction h with
  | act P e => exact ⟨e⟩
  | seq P D _ _ _ _ _ _ _ _ ih => exact ⟨(Classical.choice ih).1⟩
  | par P D _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ⟨(Classical.choice ih).1⟩

theorem finite {P : Pomset.{u} (Act Loc Val)} {Λ : List (Slot P)} {s : Footstep Loc Val}
    (h : FP P Λ s) : s.Finite := by
  induction h with
  | act P e _ L₁ L₂ s hs =>
    exact finiteFp_seqFp (finiteFp_seqFp (finiteFp_envFp L₁) (Act.finiteFp_footprint _))
      (finiteFp_envFp L₂) s hs
  | seq P D _ _ _ s₁ s₂ _ _ ok ih₁ ih₂ =>
    exact finiteFp_seqFp (A := {s₁}) (B := {s₂}) (by rintro _ rfl; exact ih₁)
      (by rintro _ rfl; exact ih₂) _ ⟨s₁, rfl, s₂, rfl, ok, rfl⟩
  | par P D _ _ s₁ s₂ _ _ z₁ z₁' z₂ z₂' c c' ih₁ ih₂ =>
    exact finiteFp_parFp (A := {s₁}) (B := {s₂}) (by rintro _ rfl; exact ih₁)
      (by rintro _ rfl; exact ih₂) _ ⟨s₁, rfl, s₂, rfl, z₁, z₁', z₂, z₂', c, c', rfl⟩

theorem single_iff {P : Pomset.{u} (Act Loc Val)} (e : P.E) (he : ∀ e', e' = e)
    (Λ : List (Slot P)) (s : Footstep Loc Val) :
    FP P Λ s ↔ ∃ L₁ L₂ : List (Loc × Val), Λ = L₁.map .inr ++ .inl e :: L₂.map .inr ∧
      s ∈ seqFp (seqFp (envFp L₁) (P.label e).footprint) (envFp L₂) := by
  constructor
  · intro h
    cases h with
    | act _ e' _ L₁ L₂ s hs =>
      obtain rfl := he e'
      exact ⟨L₁, L₂, rfl, hs⟩
    | seq _ D _ _ _ _ _ h₁ h₂ =>
      obtain ⟨a⟩ := nonempty h₁
      obtain ⟨b⟩ := nonempty h₂
      exact absurd (he a.1 ▸ a.2) (he b.1 ▸ b.2)
    | par _ D _ _ _ _ h₁ h₂ =>
      obtain ⟨a⟩ := nonempty h₁
      obtain ⟨b⟩ := nonempty h₂
      exact absurd (he a.1 ▸ a.2) (he b.1 ▸ b.2)
  · rintro ⟨L₁, L₂, rfl, hs⟩
    exact FP.act P e he L₁ L₂ s hs

omit [DecidableEq Loc] in
theorem env_split_inj {E : Type u} {e e' : E} {L₁ L₂ L₁' L₂' : List (Loc × Val)}
    (h : L₁.map Sum.inr ++ Sum.inl e :: L₂.map Sum.inr =
      L₁'.map Sum.inr ++ Sum.inl e' :: L₂'.map Sum.inr) : L₁ = L₁' ∧ L₂ = L₂' := by
  induction L₁ generalizing L₁' with
  | nil =>
    cases L₁' with
    | nil =>
      simp only [List.map_nil, List.nil_append, List.cons.injEq] at h
      exact ⟨rfl, List.map_injective_iff.2 Sum.inr_injective h.2⟩
    | cons p L => simp at h
  | cons p L ih =>
    cases L₁' with
    | nil => simp at h
    | cons q L' =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq, Sum.inr.injEq] at h
      obtain ⟨rfl, h⟩ := h
      exact ⟨by rw [(ih h).1], (ih h).2⟩

theorem single_eq {P : Pomset.{u} (Act Loc Val)} (e : P.E) (he : ∀ e', e' = e)
    (L₁ L₂ : List (Loc × Val)) :
    pomsetFp P (L₁.map .inr ++ .inl e :: L₂.map .inr) =
      seqFp (seqFp (envFp L₁) (P.label e).footprint) (envFp L₂) := by
  ext s
  change FP P _ s ↔ _
  rw [single_iff e he]
  constructor
  · rintro ⟨L₁', L₂', h, hs⟩
    obtain ⟨rfl, rfl⟩ := env_split_inj h
    exact hs
  · exact fun hs => ⟨L₁, L₂, rfl, hs⟩

end Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint
