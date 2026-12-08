module

public import Silmaril.Parse.MarkupCompare.Defs
import Silmaril.Formats.Xml.Adapter.Thms

/-! # Proofs about the XML/HTML comparison -/

public section

namespace Silmaril.Proofs.Parse.MarkupCompare

open Silmaril.Formats.Parser
open Silmaril.Formats.Xml.Adapter
open Silmaril.Parse.MarkupCompare

theorem htmlRel_functional : Functional htmlRel := partial_functional _

theorem agree_iff_agree? (bytes : Silmaril.Formats.Xml.Bytes) : Agree bytes ↔ agree? bytes = true := by
  unfold Agree agree? Corresponds
  constructor
  · rintro ⟨x, h, hx, hh, hf, he⟩
    change Silmaril.Formats.Xml.parse? bytes = some x at hx
    change Silmaril.Parse.Html.parse? bytes = some h at hh
    rw [hx, hh]
    simp [hf, he]
  · intro hb
    cases hx : Silmaril.Formats.Xml.parse? bytes with
    | none => rw [hx] at hb; cases hb
    | some x =>
      cases hh : Silmaril.Parse.Html.parse? bytes with
      | none => rw [hx, hh] at hb; cases hb
      | some h =>
        rw [hx, hh] at hb
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
        exact ⟨x, h, hx, hh, hb.1, hb.2⟩

theorem outcome_agree_iff (bytes : Silmaril.Formats.Xml.Bytes) : outcome bytes = .agree ↔ Agree bytes := by
  rw [agree_iff_agree?]
  unfold outcome agree?
  cases Silmaril.Formats.Xml.parse? bytes <;> cases Silmaril.Parse.Html.parse? bytes <;> simp
  rename_i x h
  by_cases he : htmlProj h = xmlProj x <;> by_cases hf : DocumentInFragment x = true <;> simp [he, hf]

theorem diverges_of_outcome {bytes : Silmaril.Formats.Xml.Bytes}
    (h : outcome bytes = .different ∨ outcome bytes = .xmlOnly ∨ outcome bytes = .htmlOnly) :
    Diverges bytes := by
  unfold outcome at h
  cases hx : Silmaril.Formats.Xml.parse? bytes with
  | none =>
    cases hh : Silmaril.Parse.Html.parse? bytes with
    | none => rw [hx, hh] at h; simp at h
    | some d =>
      exact .htmlOnly (fun ⟨x, hx'⟩ => by change _ = some x at hx'; rw [hx] at hx'; cases hx')
        ⟨d, hh⟩
  | some x =>
    cases hh : Silmaril.Parse.Html.parse? bytes with
    | none =>
      exact .xmlOnly ⟨x, hx⟩ (fun ⟨d, hh'⟩ => by change _ = some d at hh'; rw [hh] at hh'; cases hh')
    | some d =>
      rw [hx, hh] at h
      by_cases he : htmlProj d = xmlProj x
      · simp only [he, ite_true] at h
        split at h <;> simp at h
      · exact .different x d hx hh he

theorem agree_not_diverges {bytes : Silmaril.Formats.Xml.Bytes} (ha : Agree bytes) : ¬ Diverges bytes := by
  obtain ⟨x, h, hx, hh, _, he⟩ := ha
  intro hd
  cases hd with
  | xmlOnly _ hn => exact hn ⟨h, hh⟩
  | htmlOnly hn _ => exact hn ⟨x, hx⟩
  | different x' h' hx' hh' hne =>
    have e1 : x' = x := xmlRel_functional hx' hx
    have e2 : h' = h := htmlRel_functional hh' hh
    subst e1 e2
    exact hne he

theorem accepts_agreeRel_of_agree {bytes : Silmaril.Formats.Xml.Bytes} (ha : Agree bytes) :
    accepts agreeRel bytes := by
  obtain ⟨x, h, hx, hh, _, he⟩ := ha
  exact ⟨xmlProj x, ⟨x, hx, rfl⟩, ⟨h, hh, he⟩⟩

theorem agreeRel_functional : Functional agreeRel := by
  rintro bytes p q ⟨⟨x, hx, rfl⟩, _⟩ ⟨⟨x', hx', rfl⟩, _⟩
  rw [xmlRel_functional hx hx']

end Silmaril.Proofs.Parse.MarkupCompare
