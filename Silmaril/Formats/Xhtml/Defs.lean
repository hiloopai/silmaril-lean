module

public import Silmaril.Formats.Xml.Syntax.Defs
public import Silmaril.Formats.Xml.Defs
public import Silmaril.Formats.Svg.Defs
public import Silmaril.Encoding.Relation
public import Silmaril.Encoding.Lattice

/-!
# XHTML as an XML document profile

The XML parser supplies the carrier AST and its well-formedness relation.  This
module adds the XHTML document, namespace, and vocabulary constraints on that
AST.  It deliberately does not parse bytes and does not model the HTML parser
or browser tree builder.

`sourceThen` composes any XML-source relation with an XML-based format relation.
The source can therefore be the byte parser already in `Xml`, a future UTF-16
adapter, or a binary XML reader without changing the XHTML profile.
-/

@[expose] public section

namespace Silmaril.Formats.Xhtml

open Silmaril.Formats.Xml

def xhtmlNamespace : String := "http://www.w3.org/1999/xhtml"

/-! XHTML 1.0 Second Edition, §4.  The profile keeps this inventory explicit. -/
def vocabulary : List String := [
  "a", "abbr", "acronym", "address", "area", "b", "base", "basefont", "bdo",
  "big", "blockquote", "body", "br", "button", "caption", "center", "cite",
  "code", "col", "colgroup", "dd", "del", "dfn", "dir", "div", "dl", "dt",
  "em", "fieldset", "font", "form", "frame", "frameset", "h1", "h2", "h3",
  "h4", "h5", "h6", "head", "hr", "html", "i", "iframe", "img", "input",
  "ins", "isindex", "kbd", "label", "legend", "li", "link", "map", "menu",
  "meta", "noframes", "noscript", "object", "ol", "optgroup", "option", "p",
  "param", "pre", "q", "s", "samp", "script", "select", "small", "span",
  "strike", "strong", "style", "sub", "sup", "table", "tbody", "td", "textarea",
  "tfoot", "th", "thead", "title", "tr", "tt", "u", "ul", "var"
]

def isXhtmlName (n : ExpandedName) : Bool := n.ns == some xhtmlNamespace

def isVocabularyName (n : ExpandedName) : Bool := vocabulary.contains n.localPart

mutual
  /-- Namespace and vocabulary constraints for one XML element. -/
  def elementValid : Xml.Element → Bool
    | .mk _ n ns attrs children =>
        isXhtmlName n && isVocabularyName n &&
        ns.all (fun d => d.uri == xhtmlNamespace) &&
        attrs.all (fun a =>
          ((a.qname.pfx.isNone && a.name.ns.isNone) ||
            (a.qname.pfx == some "xml" && a.name.ns == some Xml.xmlNamespace))) &&
        nodesValid children

  def nodesValid : List Xml.Node → Bool
    | [] => true
    | .element e :: rest => elementValid e && nodesValid rest
    | .text _ :: rest | .cdata _ :: rest | .comment _ :: rest | .pi _ _ :: rest =>
        nodesValid rest
end

def rootValid (d : Xml.Document) : Bool :=
  d.root.name.localPart == "html" && elementValid d.root

/-- XHTML document and namespace constraints, after XML well-formedness. -/
def documentValid (d : Xml.Document) : Bool :=
  rootValid d && d.root.name.ns == some xhtmlNamespace

/-- The XHTML 1.0 document-type condition, kept separate from XML parsing. -/
def hasXhtmlDoctype (d : Xml.Document) : Bool :=
  d.doctype.any (fun t => t.name == "html")

/-- An XML-source relation. -/
abbrev SourceRel (σ : Type) := EncRel σ Xml.Document

/-- An XML-based format relation, independent of the source representation. -/
abbrev XmlFormatRel (α : Type) := EncRel Xml.Document α

/-- Sequentially compose a source parser with an XML-based format relation. -/
def sourceThen {σ α : Type} (source : SourceRel σ) (format : XmlFormatRel α) : EncRel σ α :=
  EncRel.comp source format

/-- XHTML documents are XML documents satisfying the XHTML profile. -/
abbrev Document := {d : Xml.Document // documentValid d = true}

/-- The graph relation of the XHTML profile over the existing XML AST. -/
def relation : XmlFormatRel Xml.Document :=
  fun source target => source = target ∧ documentValid target = true

def fromXml (d : Xml.Document) : Option Document :=
  if h : documentValid d = true then some ⟨d, h⟩ else none

/-- XML bytes composed with XHTML validation. -/
def bytesRelation : EncRel Xml.Bytes Xml.Document := sourceThen (EncRel.ofDecoder Xml.parse?) relation

/-- SVG is another XML-based format and uses the same composition seam. -/
def svgFormat : XmlFormatRel Svg.Document := fun source target => Svg.ofXml source = .ok target

def svgBytesRelation : EncRel Xml.Bytes Svg.Document :=
  sourceThen (EncRel.ofDecoder Xml.parse?) svgFormat

end Silmaril.Formats.Xhtml
