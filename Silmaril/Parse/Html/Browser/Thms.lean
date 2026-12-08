module

public import Silmaril.Parse.Html.Browser.Defs

/-!
# Checked browser-repair examples (WHATWG HTML §13.2.6)

Each example is decided by the kernel on the definitions in `Defs`. Expected
trees follow the standard; several are also html5lib fixtures (named in the
docstring), which the vendored conformance tests check verbatim.
-/

@[expose] public section

namespace Silmaril.Parse.Html.Browser

/-- `html`, `head` and `body` with the given children. -/
def page (head body : List Node) : NormalizedDocument :=
  ⟨[.element "html" [] [.element "head" [] head, .element "body" [] body]]⟩

/-! ## Implied document elements -/

/-- The empty document still gets `html`, `head` and `body` (tests1.dat#62). -/
theorem parseDocument_empty : parseDocument "" = .parsed (page [] []) := by decide

/-- Text alone is placed in an implied `body` (tests1.dat#1). -/
theorem parseDocument_text : parseDocument "Test" = .parsed (page [] [.text "Test"]) := by decide

/-- A DOCTYPE and a leading comment are children of the document. -/
theorem parseDocument_doctype_comment :
    parseDocument "<!--c--><!DOCTYPE html><p>x" =
      .parsed ⟨[.comment "c", .doctype "html" "" "",
        .element "html" [] [.element "head" [] [],
          .element "body" [] [.element "p" [] [.text "x"]]]]⟩ := by decide

/-- Void metadata goes into the implied `head`; the first other start tag opens `body`. -/
theorem parseDocument_implied_head :
    parseDocument "<meta charset=utf-8><p>x" =
      .parsed (page [.element "meta" [("charset", "utf-8")] []] [.element "p" [] [.text "x"]]) := by
  decide

/-- Metadata after `</head>` is still inserted into the head. -/
theorem parseDocument_link_after_head :
    parseDocument "<head></head><link>x" =
      .parsed (page [.element "link" [] []] [.text "x"]) := by decide

/-! ## End tags -/

/-- Before `html`, a stray end tag is ignored ... -/
theorem parseDocument_end_before_html : parseDocument "</p>" = .parsed (page [] []) := by decide

/-- ... while in `body` a stray `</p>` inserts an empty paragraph. -/
theorem parseDocument_stray_p_end :
    parseDocument "x</p>" = .parsed (page [] [.text "x", .element "p" [] []]) := by decide

/-- An unmatched end tag is ignored. -/
theorem parseDocument_stray_end : parseDocument "</span>x" = .parsed (page [] [.text "x"]) := by
  decide

/-- A block end tag closes the open inline element inside it. -/
theorem parseDocument_div_closes_span :
    parseDocument "<div><span></div>x" =
      .parsed (page [] [.element "div" [] [.element "span" [] []], .text "x"]) := by decide

/-- Block start tags close an open `p`; `li` closes the previous `li`. -/
theorem parseDocument_implied_end_tags :
    parseDocument "<p>a<div>b<li>c<li>d" =
      .parsed (page [] [.element "p" [] [.text "a"],
        .element "div" [] [.text "b", .element "li" [] [.text "c"], .element "li" [] [.text "d"]]]) := by
  decide

/-- A heading start tag closes a directly open heading. -/
theorem parseDocument_headings :
    parseDocument "<h1>a<h2>b" =
      .parsed (page [] [.element "h1" [] [.text "a"], .element "h2" [] [.text "b"]]) := by decide

/-! ## Misnested formatting: the adoption agency algorithm -/

/-- `<b>1<p>2</b>3` (adoption01.dat#3 shape): the `b` is split around the `p`. -/
theorem parseDocument_adoption_furthest_block :
    parseDocument "<b>1<p>2</b>3" =
      .parsed (page [] [.element "b" [] [.text "1"],
        .element "p" [] [.element "b" [] [.text "2"], .text "3"]]) := by decide

/-- `<b><i>x</b>y`: the still-active `i` is reconstructed for `y`. -/
theorem parseDocument_reconstruct_formatting :
    parseDocument "<b><i>x</b>y</i>" =
      .parsed (page [] [.element "b" [] [.element "i" [] [.text "x"]],
        .element "i" [] [.text "y"]]) := by decide

/-- A second `a` closes the first. -/
theorem parseDocument_nested_a :
    parseDocument "<a>1<a>2" =
      .parsed (page [] [.element "a" [] [.text "1"], .element "a" [] [.text "2"]]) := by decide

/-! ## The simplified repair is not the standard -/

/-- The close-to-match repair keeps `3` inside the `p` inside `b` instead. -/
theorem closeToMatch_furthest_block :
    parseInputWith .closeToMatch .document "<b>1<p>2</b>3" =
      .parsed (page [] [.element "b" [] [.text "1", .element "p" [] [.text "23"]]]) := by decide

theorem closeToMatch_ne_standard_furthest_block :
    parseInputWith .closeToMatch .document "<b>1<p>2</b>3" ≠ parseDocument "<b>1<p>2</b>3" := by
  decide

/-- Without reconstruction, `y` is not italic under the simplified repair. -/
theorem closeToMatch_no_reconstruction :
    parseInputWith .closeToMatch .document "<b><i>x</b>y</i>" =
      .parsed (page [] [.element "b" [] [.element "i" [] [.text "x"]], .text "y"]) := by decide

/-- On well-nested formatting both repairs agree. -/
theorem closeToMatch_agrees_well_nested :
    parseInputWith .closeToMatch .document "<b><i>x</i></b>y" =
      parseDocument "<b><i>x</i></b>y" := by decide

/-! ## Fragments -/

/-- Fragment parsing returns the context element's children, without implied
`html`/`head`/`body`. -/
theorem parseFragment_div :
    parseFragment "div" "<li>a</p>" =
      .parsed ⟨[.element "li" [] [.text "a", .element "p" [] []]]⟩ := by decide

/-- A `form` context element suppresses a nested `form` start tag. -/
theorem parseFragment_form_context :
    parseFragment "form" "<form>x" = .parsed ⟨[.text "x"]⟩ := by decide

theorem parseFragment_table_context :
    parseFragment "td" "x" = .unsupported (.fragmentContext "td") := by decide

/-- Fragment contexts outside the supported set are `unsupported`, never parsed. -/
theorem parseInput_fragment_unsupported {ctx : String} (input : String)
    (h : fragmentContextSupported ctx = false) :
    parseInput (.fragment ctx) input = .unsupported (.fragmentContext ctx) := by
  simp [parseInput, parseInputWith, Tree.initial, h]

/-! ## Unsupported is distinct from rejection -/

theorem parseDocument_table : parseDocument "<table>" = .unsupported .table := by decide

theorem parseDocument_svg : parseDocument "<p><svg>" = .unsupported (.foreignContent "svg") := by
  decide

theorem parseDocument_title : parseDocument "<title>x" = .unsupported (.rawText "title") := by
  decide

theorem parseDocument_named_reference :
    parseDocument "&copy;" = .unsupported (.namedCharacterReference "copy") := by decide

theorem parseBytes_invalid_utf8 :
    parseBytes .document ⟨#[0xFF]⟩ = .unsupported .encodingReplacement := by decide

theorem parseBytes_of_utf8 {context : InputContext} {bytes : ByteArray} {text : String}
    (h : String.fromUTF8? bytes = some text) :
    parseBytes context bytes = parseInput context text := by
  simp [parseBytes, h]

end Silmaril.Parse.Html.Browser
