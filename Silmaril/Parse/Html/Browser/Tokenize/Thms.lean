module

public import Silmaril.Parse.Html.Browser.Tokenize.Defs

/-! # Checked tokenizer examples (WHATWG HTML §13.2.5) -/

@[expose] public section

namespace Silmaril.Parse.Html.Browser

/-- Tag and attribute names are ASCII-lowercased; values keep their case. -/
theorem tokenize_lowercases_names :
    tokenize "<DIV Class=Big>" = [.startTag "div" [("class", "Big")] false, .endOfFile] := by
  decide

/-- A repeated attribute is dropped: the first occurrence wins. -/
theorem tokenize_duplicate_attribute :
    tokenize "<p a=1 a=2 A='3'>" = [.startTag "p" [("a", "1")] false, .endOfFile] := by decide

/-- Missing values are empty; the self-closing flag is recorded. -/
theorem tokenize_bare_attribute_self_closing :
    tokenize "<input disabled/>" =
      [.startTag "input" [("disabled", "")] true, .endOfFile] := by decide

/-- End tags drop their attributes; `</>` produces nothing. -/
theorem tokenize_end_tag_attributes :
    tokenize "</p x=1></>" = [.endTag "p", .endOfFile] := by decide

/-- EOF inside a tag drops the tag. -/
theorem tokenize_eof_in_tag : tokenize "a<b c=\"" = [.character 'a', .endOfFile] := by decide

/-- `<` not starting a tag is text. -/
theorem tokenize_lone_less_than :
    tokenize "1<2" = [.character '1', .character '<', .character '2', .endOfFile] := by decide

/-- Comment edge cases: `<!-->`, `--!>`, and bogus comments. -/
theorem tokenize_comments :
    tokenize "<!--><!--a--!><!x></1>" =
      [.comment "", .comment "a", .comment "x", .comment "1", .endOfFile] := by decide

/-- A DOCTYPE name is lowercased. -/
theorem tokenize_doctype : tokenize "<!doctype HTML>" = [.doctype (some "html"), .endOfFile] := by
  decide

/-- CRLF and CR become LF. -/
theorem tokenize_newlines :
    tokenize "a\r\nb\rc" =
      [.character 'a', .character '\n', .character 'b', .character '\n', .character 'c',
       .endOfFile] := by decide

/-- Numeric references: the C1 table, U+0000 and missing semicolons. -/
theorem tokenize_numeric_references :
    tokenize "&#x80;&#0;&#65" =
      [.character '€', .character '�', .character 'A', .endOfFile] := by decide

/-- The decoded named references, and a literal `&`. -/
theorem tokenize_named_subset :
    tokenize "&amp;&lt; & " =
      [.character '&', .character '<', .character ' ', .character '&', .character ' ',
       .endOfFile] := by decide

/-- Other named references stop tokenization as unsupported. -/
theorem tokenize_named_reference_unsupported :
    tokenize "x&copy;" = [.character 'x', .unsupported (.namedCharacterReference "copy")] := by
  decide

/-- Processing instructions are unsupported. -/
theorem tokenize_processing_instruction :
    tokenize "<?xml?>" = [.unsupported .processingInstruction] := by decide

end Silmaril.Parse.Html.Browser
