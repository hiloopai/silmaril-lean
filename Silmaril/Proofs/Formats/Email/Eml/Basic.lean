module

public import Silmaril.Formats.Email.Eml.Projection

public section

namespace Silmaril.Proofs.Formats.Email.Eml

open Silmaril.Formats.Email Silmaril.Formats.Email.Eml

theorem parse_sound {src r} (h : Plain.parse? src = some r) :
    Reads {} src.data.toList (.plain r) := by
  obtain ⟨t, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact t.property

theorem exact_octets {q src v} (h : Reads q src v) : v.message.frame.wire = src := by
  cases h with
  | plain hm _ _ => exact hm.1
  | mime _ hm => obtain ⟨_, hf, _⟩ := hm; exact hf.2.1.1.1

end Silmaril.Proofs.Formats.Email.Eml
