module

public import Silmaril.Formats.Parser.Defs
public import Silmaril.Formats.Svg.Defs

/-! # The XML and SVG byte parsers as parser objects

`Silmaril.Formats.Xml.parse?` and `Silmaril.Formats.Svg.parse?` enter the
relational bytes-to-AST interface `Silmaril.Formats.Parser` here, as graph
relations of partial functions (`Parser.ofPartial`). Nothing about the
parsers changes: these are names for the relations their docstrings promise.

* `xmlParserObj` is the XML 1.0 + Namespaces parser with the default
  `Xml.Limits` (nesting depth 256) as a `ParserObj`.
* `svgParserObj` is the SVG document parser. SVG is read as XML: `svgOfXml`
  is the relational AST map `Svg.ofXml`, and `Thms` proves that the SVG
  relation is exactly the relational image of the XML relation along it.
* `plainOf` and `xmlPlainObj` forget namespace processing, the prolog,
  comments and processing instructions, keeping element and attribute names
  as written, attribute values and character data. `PlainFragment` is the
  bounded fragment on which nothing but CDATA-versus-text is forgotten. This
  projection is XML-only; it does not mention HTML.
-/

@[expose] public section

namespace Silmaril.Formats.Xml.Adapter

open Silmaril.Formats.Parser

/-- The XML parser as a relation: `xmlRel bytes doc ↔ Xml.parse? bytes = some doc`. -/
def xmlRel : ParseRel Document := ofPartial parse?

/-- The XML parser as an object of the parser category. -/
def xmlParserObj : ParserObj := ⟨Document, xmlRel⟩

/-- The SVG parser as a relation. -/
def svgRel : ParseRel Svg.Document := ofPartial Svg.parse?

/-- The SVG parser as an object of the parser category. -/
def svgParserObj : ParserObj := ⟨Svg.Document, svgRel⟩

/-- Reading an XML document as an SVG document, as a relational AST map. It is
    not total: documents whose root is not `svg` in the SVG namespace have no image. -/
def svgOfXml : AstRel Document Svg.Document := fun x s => Svg.ofXml x = .ok s

/-! ## A namespace-free plain tree -/

/-- A plain markup tree: names as written, attributes as written, text. -/
inductive Plain where
  | text (value : String)
  | element (name : String) (attributes : List (String × String)) (children : List Plain)
  deriving Repr, Inhabited

mutual
/-- Decidable equality of plain trees (the derive handler does not cover nested lists). -/
def Plain.decEq : (a b : Plain) → Decidable (a = b)
  | .text v, .text w => if h : v = w then .isTrue (h ▸ rfl) else .isFalse (by intro e; cases e; exact h rfl)
  | .text _, .element .. => .isFalse (by intro e; cases e)
  | .element .., .text _ => .isFalse (by intro e; cases e)
  | .element n as cs, .element m bs ds =>
      if hn : n = m then
        if ha : as = bs then
          match Plain.decEqList cs ds with
          | .isTrue hc => .isTrue (hn ▸ ha ▸ hc ▸ rfl)
          | .isFalse hc => .isFalse (by intro e; cases e; exact hc rfl)
        else .isFalse (by intro e; cases e; exact ha rfl)
      else .isFalse (by intro e; cases e; exact hn rfl)

def Plain.decEqList : (a b : List Plain) → Decidable (a = b)
  | [], [] => .isTrue rfl
  | [], _ :: _ => .isFalse (by intro e; cases e)
  | _ :: _, [] => .isFalse (by intro e; cases e)
  | x :: xs, y :: ys =>
      match Plain.decEq x y with
      | .isTrue hx =>
          match Plain.decEqList xs ys with
          | .isTrue hxs => .isTrue (hx ▸ hxs ▸ rfl)
          | .isFalse hxs => .isFalse (by intro e; cases e; exact hxs rfl)
      | .isFalse hx => .isFalse (by intro e; cases e; exact hx rfl)
end

instance : DecidableEq Plain := Plain.decEq

/-- A qualified name as written. -/
def qnameString (q : QName) : String :=
  match q.pfx with
  | none => q.localPart
  | some p => p ++ ":" ++ q.localPart

mutual
/-- Project an element: names as written, namespace declarations dropped,
    CDATA read as text, comments and processing instructions dropped. -/
def plainOf : Element → Plain
  | .mk q _ _ attrs children =>
      .element (qnameString q) (attrs.map fun a => (qnameString a.qname, a.value)) (plainNodes children)

def plainNodes : List Node → List Plain
  | [] => []
  | .element e :: rest => plainOf e :: plainNodes rest
  | .text v :: rest | .cdata v :: rest => .text v :: plainNodes rest
  | .comment _ :: rest | .pi _ _ :: rest => plainNodes rest
end

/-- The XML parser composed with the plain projection of the root. -/
def xmlPlainObj : ParserObj := ⟨Plain, Parser.map (fun d : Document => plainOf d.root) xmlRel⟩

mutual
/-- The bounded fragment where the plain projection forgets nothing but the
    CDATA/text distinction: no prefixes, no namespace declarations, every
    expanded name in no namespace, and no comments or processing instructions
    in content. -/
def PlainFragment : Element → Bool
  | .mk q n ns attrs children =>
      q.pfx.isNone && n.ns.isNone && ns.isEmpty &&
      attrs.all (fun a => a.qname.pfx.isNone && a.name.ns.isNone) && fragmentNodes children

def fragmentNodes : List Node → Bool
  | [] => true
  | .element e :: rest => PlainFragment e && fragmentNodes rest
  | .text _ :: rest | .cdata _ :: rest => fragmentNodes rest
  | .comment _ :: _ | .pi _ _ :: _ => false
end

/-- A document is in the plain fragment: no doctype, no prolog or epilog
    nodes, and a root in `PlainFragment`. The XML declaration may be present. -/
def DocumentInFragment (d : Document) : Bool :=
  d.doctype.isNone && d.prolog.isEmpty && d.epilog.isEmpty && PlainFragment d.root

end Silmaril.Formats.Xml.Adapter
