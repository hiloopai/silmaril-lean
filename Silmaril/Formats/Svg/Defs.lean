module

public import Silmaril.Formats.Svg.Syntax.Defs
public import Silmaril.Formats.Xml.Defs

/-! # SVG documents from bytes

`parse?` is a partial function from bytes to `Svg.Document`: the bytes must be a
namespace-well-formed XML document (`Xml.parse?`) whose root element is `svg` in
the SVG namespace. It is meant to be read as the graph relation
`fun bytes doc => parse? bytes = some doc` by a generic bytes-to-AST parser
interface. `parseWithError` reports why an input was rejected. Nothing is
retrieved over the network and no entity is expanded (see `Xml.Parser`).
-/

@[expose] public section

namespace Silmaril.Formats.Svg

inductive Error where
  | xml (error : Xml.Error)
  /-- The root element is not `svg` in the SVG namespace. -/
  | notSvgRoot (name : Xml.ExpandedName)
  deriving Repr, Inhabited

def attributeOf (a : Xml.Attribute) : Attribute :=
  let name : AttributeName := match a.name.ns with
    | none => .plain a.name.localPart
    | some ns =>
        if ns == xlinkNamespace then .xlink a.name.localPart
        else if ns == Xml.xmlNamespace then .xml a.name.localPart
        else .foreign ns a.name.localPart
  ⟨name, a.value⟩

def isSvgName (n : Xml.ExpandedName) : Bool := n.ns == some svgNamespace

mutual
def elementOf : Xml.Element → Element
  | .mk _ name _ attrs children => .mk name.localPart (attrs.map attributeOf) (nodesOf children)

def nodesOf : List Xml.Node → List Node
  | [] => []
  | .element e :: rest =>
      (if isSvgName e.name then Node.element (elementOf e) else Node.foreign e) :: nodesOf rest
  | .text v :: rest | .cdata v :: rest => .text v :: nodesOf rest
  | .comment _ :: rest | .pi _ _ :: rest => nodesOf rest
end

/-- Read an XML document as an SVG document. -/
def ofXml (doc : Xml.Document) : Except Error Document :=
  if isSvgName doc.root.name && doc.root.name.localPart == "svg" then
    .ok ⟨doc.doctype, elementOf doc.root⟩
  else .error (.notSvgRoot doc.root.name)

/-- Parse an SVG document from bytes, or report the first error. -/
def parseWithError (bytes : Xml.Bytes) (limits : Xml.Limits := {}) : Except Error Document :=
  match Xml.parseWithError bytes limits with
  | .ok doc => ofXml doc
  | .error e => .error (.xml e)

/-- Parse an SVG document from bytes. -/
def parse? (bytes : Xml.Bytes) : Option Document := (parseWithError bytes).toOption

end Silmaril.Formats.Svg
