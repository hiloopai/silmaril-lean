module

public import Silmaril.Semantics.SparcTso.PomsetFootprint.Defs
public import Silmaril.Semantics.Pomset.Split.Thms
public import Silmaril.Semantics.Pomset.Thms

/-!
# Proofs: footprints are invariant under isomorphism

`FP P Λ s` transports along `e : P ≅ Q` to `FP Q (Λ.map (Slot.map e)) s`, by
induction on the derivation: each `Seq`/`Par` split `D` of `P` becomes the split
`D ∘ e⁻¹` of `Q`, and its parts correspond by `Iso.induced`.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint

open Silmaril.Semantics Silmaril.Semantics.SparcTso Pomset BState Footstep

universe u u' v w

variable {Loc : Type v} {Val : Type w}

theorem slot_label_map {P : Pomset.{u} (Act Loc Val)} {Q : Pomset.{u'} (Act Loc Val)}
    (e : Iso P Q) (x : Slot P) : (Slot.map e x).label = x.label := by
  rcases x with a | ⟨x, v⟩
  · exact e.label_eq a
  · rfl

theorem slot_map_symm {P : Pomset.{u} (Act Loc Val)} {Q : Pomset.{u'} (Act Loc Val)}
    (e : Iso P Q) (x : Slot P) : Slot.map e.symm (Slot.map e x) = x := by
  rcases x with a | w
  · exact congrArg Sum.inl (by rw [Iso.symm_toEquiv]; exact e.toEquiv.symm_apply_apply a)
  · rfl

theorem map_symm_list {P : Pomset.{u} (Act Loc Val)} {Q : Pomset.{u'} (Act Loc Val)}
    (e : Iso P Q) (Λ : List (Slot P)) : (Λ.map (Slot.map e)).map (Slot.map e.symm) = Λ := by
  simp [List.map_map, Function.comp_def, slot_map_symm]

theorem map_eq_inl_iff {P : Pomset.{u} (Act Loc Val)} {Q : Pomset.{u'} (Act Loc Val)}
    (e : Iso P Q) (x : Slot P) (q : Q.E) :
    Slot.map e x = .inl q ↔ x = .inl (e.toEquiv.symm q) := by
  rcases x with a | w
  · simp only [Slot.map, Sum.map_inl, Sum.inl.injEq]
    exact ⟨fun h => by rw [← h, Equiv.symm_apply_apply], fun h => by rw [h, Equiv.apply_symm_apply]⟩
  · simp [Slot.map]

theorem gamma_map_iso {P : Pomset.{u} (Act Loc Val)} {Q : Pomset.{u'} (Act Loc Val)}
    (e : Iso P Q) {Λ : List (Slot P)} (h : Gamma P Λ) : Gamma Q (Λ.map (Slot.map e)) := by
  obtain ⟨hU, hO⟩ := h
  refine ⟨fun q => ?_, fun i j a b hi hj hab => ?_⟩
  · obtain ⟨i, hi, hu⟩ := hU (e.toEquiv.symm q)
    refine ⟨⟨i.1, by simp⟩, ?_, fun j hj => ?_⟩
    · simp only [List.get_eq_getElem, List.getElem_map] at hi ⊢
      rw [map_eq_inl_iff]; exact hi
    · simp only [List.get_eq_getElem, List.getElem_map, map_eq_inl_iff] at hj
      have := hu ⟨j.1, by simpa using j.2⟩ (by simpa using hj)
      exact Fin.ext (by simp [← this])
  · simp only [List.get_eq_getElem, List.getElem_map, map_eq_inl_iff] at hi hj
    have := hO ⟨i.1, by simpa using i.2⟩ ⟨j.1, by simpa using j.2⟩ _ _ (by simpa using hi)
      (by simpa using hj) (by
        rw [← e.lt_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hab)
    exact this

theorem gamma_iso_iff {P : Pomset.{u} (Act Loc Val)} {Q : Pomset.{u'} (Act Loc Val)}
    (e : Iso P Q) (Λ : List (Slot P)) : Gamma Q (Λ.map (Slot.map e)) ↔ Gamma P Λ := by
  refine ⟨fun h => ?_, gamma_map_iso e⟩
  have := gamma_map_iso e.symm h
  rwa [map_symm_list] at this

variable [DecidableEq Loc]

theorem fp_map_iso {P : Pomset.{u} (Act Loc Val)} {Λ : List (Slot P)} {s : Footstep Loc Val}
    (h : FP P Λ s) : ∀ {Q : Pomset.{u'} (Act Loc Val)} (e : Iso P Q),
      FP Q (Λ.map (Slot.map e)) s := by
  induction h with
  | act P a ha L₁ L₂ s hs =>
    intro Q e
    have hl : Q.label (e.toEquiv a) = P.label a := e.label_eq a
    have := FP.act Q (e.toEquiv a)
      (fun q => by rw [← e.toEquiv.apply_symm_apply q, ha (e.toEquiv.symm q)]) L₁ L₂ s
      (by rwa [hl])
    simpa [List.map_append, List.map_map, Function.comp_def, Slot.map] using this
  | seq P D hD Λ₁ Λ₂ s₁ s₂ h₁ h₂ ok ih₁ ih₂ =>
    intro Q e
    let D' : Q.E → Prop := fun q => D (e.toEquiv.symm q)
    have hD' : ∀ a, D' (e.toEquiv a) ↔ D a := fun a => by simp [D']
    have hN : ∀ a, (fun q => ¬ D' q) (e.toEquiv a) ↔ ¬ D a := fun a => by simp [D']
    have hcut : ∀ a b, D' a → ¬ D' b → Q.lt a b := fun a b ha hb => by
      rw [← e.toEquiv.apply_symm_apply a, ← e.toEquiv.apply_symm_apply b, e.lt_iff]
      exact hD _ _ ha hb
    have := FP.seq Q D' hcut _ _ s₁ s₂ (ih₁ (e.induced hD')) (ih₂ (e.induced hN)) ok
    convert this using 1
    simp only [List.map_append, List.map_map]
    congr 1 <;> refine List.map_congr_left fun x _ => ?_ <;> rcases x with a | w <;> rfl
  | par P D hD Λ s₁ s₂ h₁ h₂ z₁ z₁' z₂ z₂' c c' ih₁ ih₂ =>
    intro Q e
    let D' : Q.E → Prop := fun q => D (e.toEquiv.symm q)
    have hD' : ∀ a, D' (e.toEquiv a) ↔ D a := fun a => by simp [D']
    have hN : ∀ a, (fun q => ¬ D' q) (e.toEquiv a) ↔ ¬ D a := fun a => by simp [D']
    have hsplit : ∀ a b, D' a → ¬ D' b → ¬ Q.lt a b ∧ ¬ Q.lt b a := fun a b ha hb => by
      rw [← e.toEquiv.apply_symm_apply a, ← e.toEquiv.apply_symm_apply b, e.lt_iff, e.lt_iff]
      exact hD _ _ ha hb
    have proj : ∀ (S : P.E → Prop) (S' : Q.E → Prop) (hS : ∀ a, S' (e.toEquiv a) ↔ S a),
        (Λ.map (Slot.map e)).filterMap (Slot.parProj S') =
          (Λ.filterMap (Slot.parProj S)).map (Slot.map (e.induced hS)) := by
      intro S S' hS
      rw [List.filterMap_map, List.map_filterMap]
      refine List.filterMap_congr fun x _ => ?_
      rcases x with a | w
      · by_cases ha : S a
        · have ha' : S' (e.toEquiv a) := (hS a).2 ha
          simp [Slot.parProj, Slot.map, ha, ha']
          rfl
        · have ha' : ¬ S' (e.toEquiv a) := fun h => ha ((hS a).1 h)
          simp only [Function.comp_apply, Slot.map, Sum.map_inl, Slot.parProj, ha, ha',
            dite_false, e.label_eq]
          split <;> rfl
      · rfl
    have := FP.par Q D' hsplit (Λ.map (Slot.map e)) s₁ s₂
      (by rw [proj D D' hD']; exact ih₁ _) (by rw [proj _ _ hN]; exact ih₂ _)
      z₁ z₁' z₂ z₂' c c'
    exact this

theorem fp_iso_iff {P : Pomset.{u} (Act Loc Val)} {Q : Pomset.{u'} (Act Loc Val)} (e : Iso P Q)
    (Λ : List (Slot P)) (s : Footstep Loc Val) :
    FP Q (Λ.map (Slot.map e)) s ↔ FP P Λ s := by
  refine ⟨fun h => ?_, fun h => fp_map_iso h e⟩
  have := fp_map_iso h e.symm
  rwa [map_symm_list] at this

end Silmaril.Proofs.Semantics.SparcTso.PomsetFootprint
