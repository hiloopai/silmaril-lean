module

public import Silmaril.Formats.Email.Category.Thms
public import Silmaril.Formats.Email.Eml.Examples

@[expose] public section

namespace Silmaril.Formats.Email.Category.Examples

open Silmaril.Formats.Email
open Silmaril.Formats.Email.Category
open Silmaril.Formats.Email.Eml.Examples

theorem raw_parser_has_exact_cid :
    Parser.raw.parse original = some (.bare (Dasl.RawCid.ofBytes original)) := by
  rfl

theorem structured_parser_reads_fixture :
    Parser.parsedStructured.parse original =
      some (.parsed (Dasl.Parsed.project .structured .preserve mail)) := by
  simp [Parser.parsedStructured, original_parses]

theorem paired_parser_reads_fixture :
    Parser.parsedRaw.parse original =
      some (.parsedRaw ⟨Dasl.Parsed.project .structured .preserve mail,
        Dasl.RawCid.ofBytes original⟩) := by
  simp [Parser.parsedRaw, original_parses]

theorem paired_projection_is_checked :
    Parser.parsedStructured.parse original =
      some (Parser.rawPairToStructured.map original (Parser.parsedRaw.parse original).getD
        (.bare (Dasl.RawCid.ofBytes original))) := by
  rw [paired_parser_reads_fixture]
  simp [Parser.rawPairToStructured]

theorem raw_and_parsed_have_distinct_objects :
    Parser.raw.parse original ≠ Parser.parsedStructured.parse original := by
  simp [Parser.raw, Parser.parsedStructured, original_parses]

theorem ascii_utf8_negative_case :
    ¬ ParserProfile.accepts .modernAscii directWire ∧
    ParserProfile.accepts .modernUtf8 directWire := by
  constructor
  · intro h
    obtain ⟨reading, hreading⟩ := h
    have framed := Wire.reads_frame hreading
    rw [direct_rejects_ascii .modern] at framed
    contradiction
  · exact ⟨direct, by
      exact direct_utf8⟩

theorem no_ascii_utf8_profile_arrow :
    ¬ ParserProfile.modernAscii ≤ ParserProfile.modernUtf8 :=
  ParserProfile.ascii_utf8_incomparable.1

end Silmaril.Formats.Email.Category.Examples
