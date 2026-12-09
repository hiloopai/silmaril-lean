module

public import Silmaril.Formats.Xml.Adapter.Defs
public import Silmaril.Formats.Xhtml.Defs
public import Silmaril.Markup.Html.Defs
public import Silmaril.Parse.Html.Browser.Defs

/-! # Comparing the bounded XML and HTML parsers

A bridge between two existing parsers. Neither is changed and no parser is
added:

* XML: `Silmaril.Formats.Xml.Adapter.xmlRel` (XML 1.0 + Namespaces, #9490);
* HTML: `Silmaril.Markup.Html.htmlRel`, the graph of `Silmaril.Parse.Html.parse?`,
  the bounded HTML fragment grammar (#9456).
  It has no tree builder, no character references, no comments and no
  declarations, and it compares tag names case-sensitively.

Both are projected to the namespace-free `Xml.Adapter.Plain` tree, a list of
top-level nodes:

* `xmlProj d = [plainOf d.root]`: names as written, namespace declarations
  dropped, CDATA read as text, comments and processing instructions dropped;
* `htmlProj h = ofHtmlList h.children`, which forgets nothing.

`Corresponds x h` holds when the XML document is in the bounded common fragment
`Xml.Adapter.DocumentInFragment` (no prefixes, no namespace declarations, no
doctype, comments or processing instructions) and the two projections are equal.
`agreeRel` is the meet, in the fixed-AST lattice on `List Plain`, of the two
projected relations. `Diverges` names the three ways the parsers can differ on
one byte string.

This file does not claim that XML and HTML are equivalent or that their ASTs
are identical. Even inside the fragment, text is compared after XML has decoded
references and HTML has kept them literally, so `&amp;` diverges. `Thms` has
kernel-checked witnesses for both agreement and divergence.

`htmlRel` is `Silmaril.Markup.Html.htmlRel`, the relation of the single bounded
HTML parser object `htmlParserObj`.

Migration: this module was `Silmaril.Parse.MarkupCompare`; its names are now
under `Silmaril.Markup.Compare`.
-/

@[expose] public section

namespace Silmaril.Markup.Compare

open Silmaril.Formats.Parser
open Silmaril.Formats.Xml.Adapter
open Silmaril.Markup.Html

mutual
/-- Read a bounded-HTML node as a plain tree. Nothing is forgotten. -/
def ofHtml : Silmaril.Parse.Html.Node → Plain
  | .text v => .text v
  | .element n as cs => .element n as (ofHtmlList cs)

def ofHtmlList : List Silmaril.Parse.Html.Node → List Plain
  | [] => []
  | c :: cs => ofHtml c :: ofHtmlList cs
end

/-- The shared projection of an XML document: its root, as a plain tree. -/
def xmlProj (d : Silmaril.Formats.Xml.Document) : List Plain := [plainOf d.root]

/-- The shared projection of an HTML fragment: its top-level nodes. -/
def htmlProj (h : Silmaril.Parse.Html.Document) : List Plain := ofHtmlList h.children

/-! ## Browser-normalized projections -/

def browserAttribute (a : String × String) : Bool :=
  a.1 != "xmlns" && !"xmlns:".toList.isPrefixOf a.1.toList

mutual
/-- Project the browser tree to the namespace-free common tree.

Browser element names are already ASCII lowercase. Namespace declaration
attributes are omitted because XML namespace processing removes them from the
XML attribute list. Comments and doctypes are omitted at this comparison
endpoint. -/
def ofBrowser : Silmaril.Parse.Html.Browser.Node → Plain
  | .text v => .text v
  | .comment _ => .text ""
  | .doctype _ _ _ => .text ""
  | .element n as cs =>
      .element n (as.filter (fun a => browserAttribute a)) (ofBrowserList cs)

def ofBrowserList : List Silmaril.Parse.Html.Browser.Node → List Plain
  | [] => []
  | .comment _ :: rest => ofBrowserList rest
  | .doctype _ _ _ :: rest => ofBrowserList rest
  | node :: rest => ofBrowser node :: ofBrowserList rest
end

def browserProj (d : Silmaril.Parse.Html.Browser.NormalizedDocument) : List Plain :=
  ofBrowserList d.children

def browserOutcomeRel (context : Silmaril.Parse.Html.Browser.InputContext) :
    ParseRel (Silmaril.Parse.Html.Browser.Outcome
      Silmaril.Parse.Html.Browser.NormalizedDocument) :=
  fun bytes outcome => Silmaril.Parse.Html.Browser.parseBytes context bytes.toByteArray = outcome

def browserRel (context : Silmaril.Parse.Html.Browser.InputContext) :
    ParseRel Silmaril.Parse.Html.Browser.NormalizedDocument :=
  fun bytes document =>
    Silmaril.Parse.Html.Browser.parseBytes context bytes.toByteArray = .parsed document

def browserDocumentRel : ParseRel Silmaril.Parse.Html.Browser.NormalizedDocument :=
  browserRel .document

def browserFragmentRel (context : String) :
    ParseRel Silmaril.Parse.Html.Browser.NormalizedDocument :=
  browserRel (.fragment context)

/-- XML parses projected to the shared plain trees. -/
def xmlCommon : FixedObj (List Plain) := Silmaril.Formats.Parser.map xmlProj xmlRel

/-- HTML parses projected to the shared plain trees. -/
def htmlCommon : FixedObj (List Plain) := Silmaril.Formats.Parser.map htmlProj htmlRel

def xhtmlRel : ParseRel Silmaril.Formats.Xml.Document := Silmaril.Formats.Xhtml.bytesRelation

def xhtmlCommon : FixedObj (List Plain) := Silmaril.Formats.Parser.map xmlProj xhtmlRel

def browserDocumentCommon : FixedObj (List Plain) :=
  Silmaril.Formats.Parser.map browserProj browserDocumentRel

def browserFragmentCommon (context : String) : FixedObj (List Plain) :=
  Silmaril.Formats.Parser.map browserProj (browserFragmentRel context)

def documentMeet : FixedObj (List Plain) :=
  xmlCommon ⊓ (xhtmlCommon ⊓ browserDocumentCommon)

def fragmentMeet (context : String) : FixedObj (List Plain) :=
  htmlCommon ⊓ browserFragmentCommon context

def sameResultAt (left right : FixedObj (List Plain)) (bytes : Silmaril.Formats.Xml.Bytes) : Prop :=
  ∃ result, left bytes result ∧ right bytes result

def equalResultsAt (left right : FixedObj (List Plain))
    (bytes : Silmaril.Formats.Xml.Bytes) : Prop :=
  ∀ result, left bytes result ↔ right bytes result

def supportsAt (relation : FixedObj (List Plain))
    (bytes : Silmaril.Formats.Xml.Bytes) : Prop := accepts relation bytes

def deterministicAt (relation : FixedObj (List Plain))
    (bytes : Silmaril.Formats.Xml.Bytes) : Prop :=
  ∀ result result', relation bytes result → relation bytes result' → result = result'

theorem sameResultAt_iff_meet_accepts (left right : FixedObj (List Plain))
    (bytes : Silmaril.Formats.Xml.Bytes) :
    sameResultAt left right bytes ↔ accepts (left ⊓ right) bytes := Iff.rfl

inductive BrowserComparison where
  | agree
  | different
  | leftOnly
  | rightOnly
  | browserUnsupported (reason : Silmaril.Parse.Html.Browser.Unsupported)
  | browserRejected (reason : Silmaril.Parse.Html.Browser.Rejection)
  | neither
  deriving DecidableEq, Repr

def browserComparison (context : Silmaril.Parse.Html.Browser.InputContext)
    (bytes : Silmaril.Formats.Xml.Bytes) : BrowserComparison :=
  match Silmaril.Formats.Xml.parse? bytes,
    Silmaril.Parse.Html.Browser.parseBytes context bytes.toByteArray with
  | some x, .parsed b =>
      if xmlProj x = browserProj b then .agree else .different
  | some _, .unsupported r => .browserUnsupported r
  | some _, .rejected r => .browserRejected r
  | none, .parsed _ => .rightOnly
  | none, .unsupported r => .browserUnsupported r
  | none, .rejected r => .browserRejected r

def htmlBrowserComparison (context : Silmaril.Parse.Html.Browser.InputContext)
    (bytes : Silmaril.Formats.Xml.Bytes) : BrowserComparison :=
  match Silmaril.Parse.Html.parse? bytes,
    Silmaril.Parse.Html.Browser.parseBytes context bytes.toByteArray with
  | some h, .parsed b =>
      if htmlProj h = browserProj b then .agree else .different
  | some _, .unsupported r => .browserUnsupported r
  | some _, .rejected r => .browserRejected r
  | none, .parsed _ => .rightOnly
  | none, .unsupported r => .browserUnsupported r
  | none, .rejected r => .browserRejected r

def browserAgree? (context : Silmaril.Parse.Html.Browser.InputContext)
    (bytes : Silmaril.Formats.Xml.Bytes) : Bool :=
  browserComparison context bytes == .agree

theorem documentMeet_supports_iff (bytes : Silmaril.Formats.Xml.Bytes) :
    supportsAt documentMeet bytes ↔ ∃ result,
      xmlCommon bytes result ∧ xhtmlCommon bytes result ∧ browserDocumentCommon bytes result := Iff.rfl

theorem fragmentMeet_supports_iff (context : String) (bytes : Silmaril.Formats.Xml.Bytes) :
    supportsAt (fragmentMeet context) bytes ↔ ∃ result,
      htmlCommon bytes result ∧ browserFragmentCommon context bytes result := Iff.rfl

/-- The XML side lies in the bounded common fragment and both projections agree. -/
def Corresponds (x : Silmaril.Formats.Xml.Document) (h : Silmaril.Parse.Html.Document) : Prop :=
  DocumentInFragment x = true ∧ htmlProj h = xmlProj x

/-- Agreement on bytes: both parsers accept and the parses correspond. -/
def Agree (bytes : Silmaril.Formats.Xml.Bytes) : Prop :=
  ∃ x h, xmlRel bytes x ∧ htmlRel bytes h ∧ Corresponds x h

/-- The common plain trees both parsers produce (meet in the fixed-AST lattice). -/
def agreeRel : FixedObj (List Plain) := xmlCommon ⊓ htmlCommon

/-- The ways the two parsers can differ on one byte string. -/
inductive Diverges (bytes : Silmaril.Formats.Xml.Bytes) : Prop where
  | xmlOnly (hx : accepts xmlRel bytes) (hh : ¬ accepts htmlRel bytes)
  | htmlOnly (hx : ¬ accepts xmlRel bytes) (hh : accepts htmlRel bytes)
  | different (x : Silmaril.Formats.Xml.Document) (h : Silmaril.Parse.Html.Document)
      (hx : xmlRel bytes x) (hh : htmlRel bytes h) (hne : htmlProj h ≠ xmlProj x)

/-- Executable check of agreement: both parse, the XML side is in the fragment,
    and the projections are equal. -/
def agree? (bytes : Silmaril.Formats.Xml.Bytes) : Bool :=
  match Silmaril.Formats.Xml.parse? bytes, Silmaril.Parse.Html.parse? bytes with
  | some x, some h => DocumentInFragment x && decide (htmlProj h = xmlProj x)
  | _, _ => false

/-- The shape of the comparison on one byte string, for executable witnesses. -/
inductive Outcome where
  | agree
  | sameShapeOutsideFragment
  | different
  | xmlOnly
  | htmlOnly
  | neither
  deriving Repr, DecidableEq

def outcome (bytes : Silmaril.Formats.Xml.Bytes) : Outcome :=
  match Silmaril.Formats.Xml.parse? bytes, Silmaril.Parse.Html.parse? bytes with
  | some x, some h =>
      if htmlProj h = xmlProj x then
        if DocumentInFragment x then .agree else .sameShapeOutsideFragment
      else .different
  | some _, none => .xmlOnly
  | none, some _ => .htmlOnly
  | none, none => .neither

end Silmaril.Markup.Compare
