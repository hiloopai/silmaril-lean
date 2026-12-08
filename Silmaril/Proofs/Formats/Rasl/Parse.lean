module

public import Silmaril.Formats.Rasl.Defs
public import Silmaril.Formats.Cbor.Drisl.Cid.Thms

@[expose] public section

/-! What a successful RASL parse says about its input, and what its meaning depends on. -/

namespace Silmaril.Proofs.Formats.Rasl

open Silmaril.Formats.Cbor.Drisl
open Silmaril.Formats.Rasl
open Silmaril.Formats.Rasl.Url (Outcome)

theorem map_eq_ok {F U α β : Type} {f : α → β} {o : Outcome F U α} {b : β}
    (h : o.map f = .ok b) : ∃ a, o = .ok a ∧ f a = b := by
  cases o <;> simp_all [Outcome.map]

theorem map_map {F U α β γ : Type} (f : α → β) (g : β → γ) (o : Outcome F U α) :
    (o.map f).map g = o.map (g ∘ f) := by
  cases o <;> rfl

theorem interpretRecord_ok {record : Url.Record} {parsed : Parsed}
    (h : interpretRecord record = .ok parsed) :
    parsed.record = record ∧ ∃ authority, record.authority = some authority ∧
      (Cid.codec .dasl).read? (String.ofList authority.host) = some parsed.cid := by
  unfold interpretRecord at h
  split at h
  · cases h
  · rename_i authority same
    split at h
    · cases h
    · rename_i cid read
      obtain ⟨hints, -, rfl⟩ := map_eq_ok h
      exact ⟨rfl, authority, same, read⟩

theorem parseNonSpecial_scheme {scheme rest : List Char} {record : Url.Record}
    (h : Url.parseNonSpecial scheme rest = .ok record) : record.scheme = scheme := by
  unfold Url.parseNonSpecial at h
  repeat' split at h
  all_goals first | (injection h with h; rw [← h]) | cases h

theorem parse_ok {input : String} {parsed : Parsed} (h : parse input = .ok parsed) :
    parsed.record.scheme = "rasl".toList ∧ ∃ authority, parsed.record.authority = some authority ∧
      (Cid.codec .dasl).render parsed.cid = String.ofList authority.host := by
  unfold parse at h
  split at h
  · cases h
  · rename_i scheme rest _
    split at h
    · rename_i registered
      have : scheme = "rasl".toList := by simpa [registeredSchemes] using registered
      subst this
      unfold interpret at h
      split at h
      · obtain ⟨same, authority, has, read⟩ := interpretRecord_ok h
        refine ⟨?_, authority, same ▸ has, Cid.read_eq_some_iff.mp read⟩
        rw [same]; exact parseNonSpecial_scheme (by assumption)
      all_goals cases h
    · cases h

theorem interpretRecord_meaning_congr {record record' : Url.Record}
    (host : record.authority.map (·.host) = record'.authority.map (·.host))
    (query : record.query = record'.query) :
    (interpretRecord record).map Parsed.meaning = (interpretRecord record').map Parsed.meaning := by
  unfold interpretRecord
  cases h : record.authority <;> cases h' : record'.authority <;> simp_all
  split <;> simp [map_map, Function.comp_def, Parsed.meaning]

end Silmaril.Proofs.Formats.Rasl
