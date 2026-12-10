module

public import Silmaril.Formats.Xml.Syntax.Defs

/-! # SVG documents: the syntax tree

An SVG document is an XML document whose root element is `svg` in the SVG
namespace. This tree keeps its structure and nothing else:

* elements in the SVG namespace become `Element`s, with their local name;
* elements in any other namespace (or none), such as XHTML inside
  `foreignObject` or RDF inside `metadata`, are kept unchanged as `foreign`
  XML subtrees;
* attributes are classified by namespace: no namespace, XLink, the `xml`
  namespace, or another namespace; their values stay strings;
* character data and CDATA sections become `text` nodes, one per XML text or
  CDATA node: adjacent ones are not merged, so `a<![CDATA[b]]>` is two nodes;
  comments and processing instructions are not kept;
* a foreign subtree is kept as XML throughout, including any SVG-namespace
  element nested inside it (for example SVG inside XHTML inside
  `foreignObject`).

Attribute microsyntaxes (path data, transforms, lengths, colours), CSS in
`style` elements and attributes, content models, the DOM, referencing and
rendering are outside this module. `elementNames` is the element index of SVG 2
(Appendix F of the pinned Candidate Recommendation, see
[docs/projects/formats/xml-svg.md](../../../../docs/projects/formats/xml-svg.md)); an element in
the SVG namespace that is not listed there is kept with its name.
-/

@[expose] public section

namespace Silmaril.Formats.Svg

open Silmaril.Formats.Xml (ExpandedName)

def svgNamespace : String := "http://www.w3.org/2000/svg"
def xlinkNamespace : String := "http://www.w3.org/1999/xlink"

/-- The elements of SVG 2, Appendix F "Element Index". -/
def elementNames : List String := [
  "a", "animate", "animateMotion", "animateTransform", "circle", "clipPath", "defs", "desc",
  "ellipse", "feBlend", "feColorMatrix", "feComponentTransfer", "feComposite",
  "feConvolveMatrix", "feDiffuseLighting", "feDisplacementMap", "feDistantLight",
  "feDropShadow", "feFlood", "feFuncA", "feFuncB", "feFuncG", "feFuncR", "feGaussianBlur",
  "feImage", "feMerge", "feMergeNode", "feMorphology", "feOffset", "fePointLight",
  "feSpecularLighting", "feSpotLight", "feTile", "feTurbulence", "filter", "foreignObject",
  "g", "image", "line", "linearGradient", "marker", "mask", "metadata", "mpath", "path",
  "pattern", "polygon", "polyline", "radialGradient", "rect", "script", "set", "stop",
  "style", "svg", "switch", "symbol", "text", "textPath", "title", "tspan", "use", "view"]

/-- An attribute name, classified by namespace. -/
inductive AttributeName where
  | plain (localPart : String)
  | xlink (localPart : String)
  | xml (localPart : String)
  | foreign (ns localPart : String)
  deriving Repr, DecidableEq, Inhabited

structure Attribute where
  name : AttributeName
  value : String
  deriving Repr, DecidableEq, Inhabited

mutual
/-- An element in the SVG namespace. -/
inductive Element where
  | mk (localPart : String) (attributes : List Attribute) (children : List Node)

inductive Node where
  | element (element : Element)
  /-- An element outside the SVG namespace, as XML. -/
  | foreign (element : Xml.Element)
  | text (value : String)
end

deriving instance Repr, BEq for Element, Node

instance : Inhabited Element := ⟨.mk "svg" [] []⟩

namespace Element
def localPart : Element → String | .mk n _ _ => n
def attributes : Element → List Attribute | .mk _ as _ => as
def children : Element → List Node | .mk _ _ cs => cs
/-- The element is listed in the SVG 2 element index. -/
def isKnown (e : Element) : Bool := elementNames.contains e.localPart
end Element

/-- An SVG document: the root `svg` element and the document type declaration,
    if any (recorded, never retrieved). -/
structure Document where
  doctype : Option Xml.Doctype
  root : Element
  deriving Repr, Inhabited

end Silmaril.Formats.Svg
