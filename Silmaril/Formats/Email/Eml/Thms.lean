module

public import Silmaril.Formats.Email.Eml.Projection
import Silmaril.Proofs.Formats.Email.Eml.Basic

public section

namespace Silmaril.Formats.Email.Eml

theorem parse_sound {src r} (h : Plain.parse? src = some r) :
    Reads {} src.data.toList (.plain r) := Proofs.Formats.Email.Eml.parse_sound h

theorem exact_octets {q src v} (h : Reads q src v) : v.message.frame.wire = src :=
  Proofs.Formats.Email.Eml.exact_octets h

theorem hook_sound {src m} (h : hook.parses src m) :
    ∃ r, Reads {} src.data.toList (.plain r) ∧ project? r = some m :=
  let ⟨r, parsed, projected⟩ := Option.bind_eq_some_iff.mp h
  ⟨r, parse_sound parsed, projected⟩

end Silmaril.Formats.Email.Eml
