module

public import Silmaril.Formats.Email.Mime.EncodedWord.Defs
import Silmaril.Proofs.Formats.Email.Mime.EncodedWord.Basic

/-! # Soundness and scoped sender round trips -/

@[expose] public section

namespace Silmaril.Formats.Email.Mime.EncodedWord

open Silmaril.Proofs.Formats.Email.Mime.EncodedWord

theorem fields?_wire {f : Fields} (lex : f.lexical) (bound : f.wire.length ≤ 75) :
    fields? f.wire = some f := fields_wire lex bound

theorem decode_encodeContent (ctx : Context) (m : Method) (p : Octets) :
    decodeContent? ctx m (encodeContent m p) = some p := content_roundtrip ctx m p

theorem receive_decodes {s : Site} {wire : Octets} {v : Value} (h : receive s wire = .decoded v) :
    Decodes s wire v := receive_sound h

/-- A successful generation recovers the supplied octets and their complete
interpretation in this charset, through the receiver's usual wire entry point. -/
theorem receive_generate {s : Site} {cs : Charset} {m : Method} {p w : Octets}
    (h : generate? s cs m p = some w) :
    ∃ t, cs.interpret p = some t ∧ receive s w = .decoded ⟨cs.label, p, t⟩ :=
  generate_roundtrip h

/-- Specialization to Unicode text supplied to the generator in UTF-8. -/
theorem receive_generate_utf8 {s : Site} {m : Method} {text : String} {w : Octets}
    (h : generate? s .utf8 m (Unicode.utf8 text) = some w) :
    receive s w = .decoded ⟨Charset.utf8.label, Unicode.utf8 text, text⟩ := by
  obtain ⟨t, ht, result⟩ := receive_generate h
  have eq : text = t := by simpa [Charset.interpret] using ht
  simpa only [← eq] using result

/-- Every octet of an ASCII-only fallback word displays as its ASCII character. -/
theorem asciiSubsetDisplay_of_ascii {p : Octets} (h : ∀ b ∈ p, b < 128) :
    asciiSubsetDisplay p = Unicode.latin1 p :=
  congrArg String.ofList (List.map_congr_left fun b hb => ite_eq_left (h b hb))

/-- Compose with a caller's grammar over charset-labelled values. -/
theorem receive_comp {α : Type} {s : Site} {wire : Octets} {v : Value} {a : α}
    {inner : EncRel Value α} (h : receive s wire = .decoded v) (hi : inner v a) :
    ((Decodes s).comp inner) wire a := ⟨v, receive_decodes h, hi⟩

end Silmaril.Formats.Email.Mime.EncodedWord
