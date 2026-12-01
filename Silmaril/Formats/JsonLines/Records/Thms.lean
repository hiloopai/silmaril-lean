module

public import Silmaril.Formats.JsonLines.Records.Defs
public import Silmaril.Prelude.KLBytes.Thms
import Silmaril.Proofs.Formats.JsonLines.Records.Basic

/-!
# JSON Lines records: laws

* `lineStart?_of_mem_lines`, `content_of_mem_lines`, `lf_not_mem_content`: the one-pass line
  walk agrees with `KLBytes.lineStart?` and `KLBytes.slice`;
* `parse_error_lineStart?`, `parse_error_offset`, `parse_error_json`: an error's line start is
  `lineStart?` of its line, its absolute offset is the record start plus the relative `JsonDemo`
  offset (or the line start, or EOF), and a JSON error is exactly what `JsonDemo.parse` reports
  on the record's slice;
* `parse_record`: each record is `JsonDemo.parse` of the slice at its line start.
-/

@[expose] public section

namespace Silmaril.Formats.JsonLines.Records

/-- The walk finds line `l.index` where `KLBytes.lineStart?` does. -/
theorem lineStart?_of_mem_lines {t : KLBytes} {l : Line} (h : l ∈ lines t) :
    t.lineStart? l.index = some l.start :=
  Proofs.Formats.JsonLines.Records.lineStart?_of_mem_lines h

/-- A line's content is the slice of the document starting at the line start. -/
theorem content_of_mem_lines {t : KLBytes} {l : Line} (h : l ∈ lines t) :
    ∃ hw : l.start + l.content.length ≤ t.byteCount,
      (t.slice l.start l.content.length hw).toBytes.toList = l.content :=
  Proofs.Formats.JsonLines.Records.content_of_mem_lines h

theorem lf_not_mem_content {t : KLBytes} {l : Line} (h : l ∈ lines t) : 0x0A ∉ l.content :=
  Proofs.Formats.JsonLines.Records.lf_not_mem_content h

/-- An error's `recordStart` is where its line starts. -/
theorem parse_error_lineStart? {cfg : Config} {t : KLBytes} {e : Error}
    (h : parse cfg t = .error e) : t.lineStart? e.line = some e.recordStart :=
  Proofs.Formats.JsonLines.Records.parse_error_lineStart? h

/-- **Offset law.** The absolute offset of an error is the record start plus `JsonDemo`'s
relative offset (lexical or syntax, EOF included), the line start for a blank line, and EOF for
a missing final newline. -/
theorem parse_error_offset {cfg : Config} {t : KLBytes} {e : Error}
    (h : parse cfg t = .error e) :
    e.offset = match e.kind with
      | .json je => e.recordStart + jsonOffset je
      | .blankLine => e.recordStart
      | .missingFinalNewline => t.byteCount :=
  Proofs.Formats.JsonLines.Records.parse_error_offset h

/-- A JSON error is the error `JsonDemo.parse` gives on the record's slice. -/
theorem parse_error_json {cfg : Config} {t : KLBytes} {e : Error} {je : JsonDemo.Error}
    (h : parse cfg t = .error e) (hk : e.kind = .json je) :
    ∃ len, ∃ hw : e.recordStart + len ≤ t.byteCount,
      JsonDemo.parse (t.slice e.recordStart len hw).toBytes.toList = .error je :=
  Proofs.Formats.JsonLines.Records.parse_error_json h hk

/-- Every record is `JsonDemo.parse` of the slice at its line start. -/
theorem parse_record {cfg : Config} {t : KLBytes} {rs : List Record} {r : Record}
    (h : parse cfg t = .ok rs) (hr : r ∈ rs) :
    t.lineStart? r.line = some r.start ∧ ∃ len, ∃ hw : r.start + len ≤ t.byteCount,
      JsonDemo.parse (t.slice r.start len hw).toBytes.toList = .ok r.value :=
  Proofs.Formats.JsonLines.Records.parse_record h hr

end Silmaril.Formats.JsonLines.Records

end
