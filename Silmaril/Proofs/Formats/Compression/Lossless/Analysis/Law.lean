module

public import Silmaril.Formats.Compression.Lossless.Analysis.Law.Defs

public section

namespace Silmaril.Proofs.Formats.Compression.Lossless.Analysis.Law

open Silmaril.Formats.Compression.Lossless
open Silmaril.Formats.Compression.Lossless.Analysis

universe u v

variable {α : Type u} {β : Type v}

theorem total_map (f : α → β) (law : Law α) : (law.map f).total = law.total := by
  simp [Law.map, Law.total, Function.comp_def]

theorem mass_map (f : α → β) (law : Law α) (P : β → Prop) [DecidablePred P] :
    (law.map f).mass P = law.mass (fun x => P (f x)) := by
  simp [Law.map, Law.mass, Function.comp_def]

theorem outcome_failed_iff (enc : α → Option Bytes) (measure : α → Nat) (x : α) :
    outcome enc measure x = .failed ↔ enc x = none := by
  unfold outcome
  split
  · simp_all
  · rename_i stored h
    split <;> simp_all

theorem outcome_ratio {enc : α → Option Bytes} {measure : α → Nat} {x : α} {r : Rat}
    (h : outcome enc measure x = .ratio r) :
    ∃ stored, enc x = some stored ∧ ratio measure stored x = some r := by
  unfold outcome at h
  split at h
  · cases h
  · rename_i stored hs
    split at h
    · cases h
    · rename_i r' hr
      cases h
      exact ⟨stored, hs, hr⟩

theorem outcome_zeroMeasure_iff (enc : α → Option Bytes) (measure : α → Nat) (x : α) :
    outcome enc measure x = .zeroMeasure ↔ (enc x).isSome ∧ measure x = 0 := by
  unfold outcome
  split
  · simp_all
  · rename_i stored hs
    split
    · rename_i hr
      simp only [ratio] at hr
      split at hr <;> simp_all
    · rename_i r hr
      simp only [ratio] at hr
      split at hr <;> simp_all

theorem ratio_sound {R : Rel α} {enc : α → Option Bytes} (sound : EncoderSound R enc)
    {measure : α → Nat} {x : α} {r : Rat} (h : outcome enc measure x = .ratio r) :
    ∃ stored, R stored x ∧ ratio measure stored x = some r := by
  obtain ⟨stored, hs, hr⟩ := outcome_ratio h
  exact ⟨stored, sound x stored hs, hr⟩

theorem total_ratioLaw (enc : α → Option Bytes) (measure : α → Nat) (law : Law α) :
    (ratioLaw enc measure law).total = law.total :=
  total_map _ law

theorem mass_failed (enc : α → Option Bytes) (measure : α → Nat) (law : Law α) :
    (ratioLaw enc measure law).mass (· = .failed) = law.mass (fun x => enc x = none) := by
  unfold ratioLaw
  rw [mass_map]
  simp only [Law.mass, outcome_failed_iff]

theorem total_eq_mass_add (law : Law α) (P : α → Prop) [DecidablePred P] :
    law.total = law.mass P + law.mass (fun x => ¬ P x) := by
  induction law with
  | nil => rfl
  | cons p law ih =>
    simp only [Law.total, Law.mass, List.map_cons, List.sum_cons] at ih ⊢
    split <;> simp_all <;> omega

theorem within_of_ratio {R : Rel α} {enc : α → Option Bytes} (sound : EncoderSound R enc)
    {measure : α → Nat} {scope : α → Prop} {p q : Nat} (all : AllWithin R measure scope p q)
    {x : α} (hx : scope x) {r : Rat} (h : outcome enc measure x = .ratio r) :
    ∃ stored, enc x = some stored ∧ ratio measure stored x = some r ∧ Within measure p q stored x := by
  obtain ⟨stored, hs, hr⟩ := outcome_ratio h
  exact ⟨stored, hs, hr, all stored x hx (sound x stored hs)⟩

end Silmaril.Proofs.Formats.Compression.Lossless.Analysis.Law
