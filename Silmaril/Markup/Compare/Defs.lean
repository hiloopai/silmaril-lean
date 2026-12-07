module

public import Silmaril.Formats.Xml.Adapter.Defs
public import Silmaril.Markup.Html.Defs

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

/-- XML parses projected to the shared plain trees. -/
def xmlCommon : FixedObj (List Plain) := Silmaril.Formats.Parser.map xmlProj xmlRel

/-- HTML parses projected to the shared plain trees. -/
def htmlCommon : FixedObj (List Plain) := Silmaril.Formats.Parser.map htmlProj htmlRel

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
