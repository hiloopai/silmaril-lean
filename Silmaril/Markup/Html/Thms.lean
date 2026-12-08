module

public import Silmaril.Markup.Html.Defs
public import Silmaril.Formats.Parser.Thms

/-! # Facts about the bounded HTML parser object

The relation is functional, and acceptance is exactly `Html.parse?` succeeding.
The witnesses are kernel-checked: invalid UTF-8, an unquoted attribute, a
mismatched close tag and a declaration are rejected, and quoted attributes and
nesting are accepted. -/

public section

namespace Silmaril.Markup.Html

open Silmaril.Formats.Parser

theorem htmlRel_iff (bytes : Silmaril.Parse.Html.Bytes) (d : Silmaril.Parse.Html.Document) :
    htmlRel bytes d ↔ Silmaril.Parse.Html.parse? bytes = some d := Iff.rfl

theorem htmlParserObj_parse : htmlParserObj.parse = htmlRel := rfl

theorem htmlRel_functional : Functional htmlRel := partial_functional _

theorem htmlParserObj_functional : Functional htmlParserObj.parse := htmlRel_functional

theorem accepts_htmlRel_iff_isSome (bytes : Silmaril.Parse.Html.Bytes) :
    accepts htmlRel bytes ↔ (Silmaril.Parse.Html.parse? bytes).isSome := by
  simp only [Option.isSome_iff_exists]; rfl

theorem rejects_invalid_utf8 : ¬ accepts htmlRel [0xC0, 0x80] := by
  rw [accepts_htmlRel_iff_isSome]; decide

theorem rejects_unquoted_attribute : ¬ accepts htmlRel "<img src=x/>".toUTF8.data.toList := by
  rw [accepts_htmlRel_iff_isSome]; decide

theorem rejects_mismatched_close : ¬ accepts htmlRel "<div></span>".toUTF8.data.toList := by
  rw [accepts_htmlRel_iff_isSome]; decide

theorem rejects_declaration : ¬ accepts htmlRel "<!doctype html>".toUTF8.data.toList := by
  rw [accepts_htmlRel_iff_isSome]; decide

theorem accepts_nested : accepts htmlRel "<main><a href='next.html'>Next</a></main>".toUTF8.data.toList := by
  rw [accepts_htmlRel_iff_isSome]; decide

end Silmaril.Markup.Html
