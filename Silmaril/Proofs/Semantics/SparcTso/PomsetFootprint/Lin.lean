module

public import Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint.Cut

/-!
# Proofs: footprints of linear pomsets (Cor. 3.7)

For a chain `e₁ < ⋯ < eₙ` (`n ≥ 1`) of events making up `P↾S`,
`⟦P↾S⟧_{E₀;{e₁};E₁;⋯;{eₙ};Eₙ} = ⟦E₀⟧* ◁ ⟦λ₁⟧ ◁ ⟦E₁⟧* ◁ ⋯ ◁ ⟦λₙ⟧ ◁ ⟦Eₙ⟧*`, by
cutting off the first event and applying `Act`.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint

open Silmaril.Semantics Silmaril.Semantics.SparcTso Pomset BState Footstep

universe u v w

variable {Loc : Type v} {Val : Type w} [DecidableEq Loc]

/-- One-event sub-pomsets have exactly the footsteps of `Act`. -/
theorem fpr_single {P : Pomset.{u} (Act Loc Val)} {S : P.E → Prop} (e : P.E)
    (hS : ∀ a, S a ↔ a = e) (L₁ L₂ : List (Loc × Val)) (s : Footstep Loc Val) :
    FPR P S (L₁.map .inr ++ .inl e :: L₂.map .inr) s ↔
      s ∈ seqFp (seqFp (envFp L₁) (P.label e).footprint) (envFp L₂) := by
  constructor
  · intro h
    obtain ⟨Λ', hΛ, f⟩ := fpr_to_fp h
    have he : ∀ a : (P.induced S).E, a = ⟨e, (hS e).2 rfl⟩ :=
      fun a => Subtype.ext ((hS a.1).1 a.2)
    obtain ⟨M₁, M₂, rfl, hs⟩ := (single_iff _ he Λ' s).1 f
    have : L₁.map Sum.inr ++ (Sum.inl e : Slot P) :: L₂.map Sum.inr =
        M₁.map Sum.inr ++ Sum.inl e :: M₂.map Sum.inr := by
      rw [hΛ]; simp only [List.map_append, List.map_map, List.map_cons]; rfl
    obtain ⟨rfl, rfl⟩ := env_split_inj this
    exact hs
  · intro hs
    exact FPR.act S e ((hS e).2 rfl) (fun a ha => (hS a).1 ha) L₁ L₂ s hs

omit [DecidableEq Loc] in
theorem linEnv_events {P : Pomset.{u} (Act Loc Val)} (es : List (P.E × List (Loc × Val)))
    (a : P.E) : .inl a ∈ linEnv es ↔ a ∈ es.map Prod.fst := by
  induction es with
  | nil => simp [linEnv]
  | cons p es ih =>
    obtain ⟨e, E⟩ := p
    simp [linEnv, ih, eq_comm]

/-- Cor. 3.7 inside an ambient pomset. -/
theorem fpr_lin {P : Pomset.{u} (Act Loc Val)} :
    ∀ (es : List (P.E × List (Loc × Val))) (S : P.E → Prop), es ≠ [] →
      (es.map Prod.fst).Pairwise P.lt → (∀ a, S a ↔ a ∈ es.map Prod.fst) →
      ∀ (E₀ : List (Loc × Val)) (s : Footstep Loc Val),
        FPR P S (E₀.map .inr ++ linEnv es) s ↔
          s ∈ seqFp (envFp E₀) (linFp (es.map fun p => (P.label p.1, p.2)))
  | [], _, h, _, _, _, _ => absurd rfl h
  | [(e, E)], S, _, _, hS, E₀, s => by
    have : E₀.map Sum.inr ++ linEnv [(e, E)] =
        E₀.map Sum.inr ++ (Sum.inl e : Slot P) :: E.map Sum.inr := by
      simp [linEnv]
    rw [this, fpr_single e (fun a => by simpa using hS a)]
    simp only [List.map_cons, List.map_nil, linFp, seqFp_unitFp, seqFp_assoc]
  | (e, E) :: (e', E') :: rest, S, _, hp, hS, E₀, s => by
    let T : P.E → Prop := fun a => a = e
    have hp' := List.pairwise_cons.1 hp
    have hTS : ∀ a, T a → S a := fun a ha => (hS a).2 (by simp [T] at ha; simp [ha])
    have hcut : ∀ a b, T a → S b → ¬ T b → P.lt a b := by
      intro a b ha hb hnb
      simp only [T] at ha hnb; subst ha
      have := (hS b).1 hb
      simp only [List.map_cons, List.mem_cons] at this
      rcases this with rfl | h
      · exact absurd rfl hnb
      · exact hp'.1 b (by simpa using h)
    have hnot : ∀ a, a ∈ ((e', E') :: rest).map Prod.fst → ¬ T a := by
      intro a ha hTa
      simp only [T] at hTa; subst hTa
      exact P.lt_irrefl a (hp'.1 a ha)
    have hrest : ∀ a, (S a ∧ ¬ T a) ↔ a ∈ ((e', E') :: rest).map Prod.fst := by
      intro a
      constructor
      · rintro ⟨ha, hna⟩
        have := (hS a).1 ha
        simp only [List.map_cons, List.mem_cons] at this ⊢
        rcases this with rfl | h
        · exact absurd rfl hna
        · exact h
      · intro ha
        exact ⟨(hS a).2 (List.mem_cons_of_mem _ ha), hnot a ha⟩
    have hΛ : E₀.map Sum.inr ++ linEnv ((e, E) :: (e', E') :: rest) =
        (E₀.map Sum.inr ++ (Sum.inl e : Slot P) :: E.map Sum.inr) ++
          ([].map Sum.inr ++ linEnv ((e', E') :: rest)) := by
      simp [linEnv]
    have ih := fpr_lin ((e', E') :: rest) (fun a => S a ∧ ¬ T a) (List.cons_ne_nil _ _) hp'.2
      hrest []
    rw [hΛ]
    constructor
    · intro h
      obtain ⟨t₁, t₂, f₁, f₂, ok, rfl⟩ := fpr_cut h T hTS hcut ⟨e, rfl⟩
        ⟨e', (hS e').2 (by simp), hnot e' (by simp)⟩ _ _ rfl
        (fun a ha => by
          simp only [List.mem_append, List.mem_map, List.mem_cons, reduceCtorEq, and_false,
            exists_false, false_or, or_false, Sum.inl.injEq] at ha
          exact ha)
        (fun a ha => hnot a (by
          simpa [linEnv_events] using ha))
      have g₁ := (fpr_single e (fun a => Iff.rfl) E₀ E t₁).1 f₁
      have g₂ := (ih t₂).1 f₂
      change t₂ ∈ seqFp unitFp _ at g₂
      rw [unitFp_seqFp] at g₂
      have : t₁.seq t₂ ∈ seqFp (seqFp (seqFp (envFp E₀) (P.label e).footprint) (envFp E))
          (linFp (((e', E') :: rest).map fun p => (P.label p.1, p.2))) :=
        ⟨t₁, g₁, t₂, g₂, ok, rfl⟩
      simp only [List.map_cons, linFp, seqFp_assoc] at this ⊢
      exact this
    · intro h
      simp only [List.map_cons, linFp] at h
      have h' : s ∈ seqFp (seqFp (seqFp (envFp E₀) (P.label e).footprint) (envFp E))
          (linFp (((e', E') :: rest).map fun p => (P.label p.1, p.2))) := by
        simp only [List.map_cons, linFp, seqFp_assoc] at h ⊢; exact h
      obtain ⟨t₁, g₁, t₂, g₂, ok, rfl⟩ := h'
      refine FPR.seq S T hTS hcut _ _ t₁ t₂ ((fpr_single e (fun a => Iff.rfl) E₀ E t₁).2 g₁)
        ((ih t₂).2 ?_) ok
      change t₂ ∈ seqFp unitFp _
      rw [unitFp_seqFp]; exact g₂

end Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint
