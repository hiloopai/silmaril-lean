module

public import Silmaril.Formats.Email.Eml.Projection
public import Silmaril.Formats.Email.Eml.Plain
import Silmaril.Proofs.Formats.Email.Eml.Basic

public section

namespace Silmaril.Formats.Email.Eml

theorem parse_sound {src r} (h : Plain.parse? src = some r) :
    Reads {} src.data.toList (.plain r) := Proofs.Formats.Email.Eml.parse_sound h

theorem Plain.parse_sound {src r} (h : Plain.parse? src = some r) :
    Reads {} src.data.toList (.plain r) := Eml.parse_sound h

/-- RFC 2045 receipt preserves the complete strict derivation's bytes, typed
message, header observations and recursive content. -/
theorem strict_reads_receive {q : Profile} {src v} (h : Reads { q with transfer := .strict } src v) :
    Reads { q with transfer := .receive } src v := Proofs.Formats.Email.Eml.strict_reads_receive h

theorem exact_octets {q src v} (h : Reads q src v) : v.message.frame.wire = src :=
  Proofs.Formats.Email.Eml.exact_octets h

/-- A nested global message must carry direct international header evidence.
This conclusion mentions neither the outer transfer spelling nor leaf text. -/
theorem global_headers {M : Type} {reader : Mime.Entity.Reader M} {ctx h w m inner v}
    (body : Mime.Entity.Body reader ctx h w (.globalMessage m inner v)) :
    inner.internationalValues ∨ v.InternationalPart := by
  cases body with | globalMessage _ _ _ _ high => exact high

theorem hook_sound {src m} (h : hook.parses src m) :
    ∃ r, Reads {} src.data.toList (.plain r) ∧ project? r = some m :=
  let ⟨r, parsed, projected⟩ := Option.bind_eq_some_iff.mp h
  ⟨r, parse_sound parsed, projected⟩

end Silmaril.Formats.Email.Eml
