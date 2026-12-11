module

/-! # XML 1.0 documents with namespaces: the syntax tree

The data produced by `Silmaril.Formats.Xml.Parser` for a namespace-well-formed
XML 1.0 (Fifth Edition) document under Namespaces in XML 1.0 (Third Edition);
both are pinned in [docs/projects/formats/xml-svg.md](../../../../docs/projects/formats/xml-svg.md).
Production numbers `[n]` refer to XML 1.0, `NSC`/`[n]` with "NS" to Namespaces.

* Character data is kept after line-end normalization (§2.11), with character
  references and the five predefined entities replaced. Attribute values are
  normalized as CDATA attributes (§3.3.3): there is no DTD to declare a type.
* CDATA sections, comments and processing instructions are kept as nodes.
  Adjacent character data and references form one `text` node.
* Whitespace in the prolog and after the root element is not kept.
* Each element and attribute has its qualified name as written and its
  expanded name `(namespace, local)` after namespace processing. Namespace
  declarations (`xmlns`, `xmlns:p`) are listed separately and are not
  attributes.
-/

@[expose] public section

namespace Silmaril.Formats.Xml

/-- The XML declaration `[23]`. -/
structure XmlDecl where
  version : String
  encoding : Option String
  standalone : Option Bool
  deriving Repr, DecidableEq, Inhabited

/-- An external identifier `[75]`. It is recorded and never retrieved. -/
inductive ExternalId where
  | system (systemLiteral : String)
  | pub (publicId systemLiteral : String)
  deriving Repr, DecidableEq, Inhabited

/-- A document type declaration `[28]` without internal subset. -/
structure Doctype where
  name : String
  externalId : Option ExternalId
  deriving Repr, DecidableEq, Inhabited

/-- A qualified name as written (NS `[7]`). -/
structure QName where
  pfx : Option String
  localPart : String
  deriving Repr, DecidableEq, Inhabited

/-- An expanded name: a namespace name (none for no namespace) and a local name. -/
structure ExpandedName where
  ns : Option String
  localPart : String
  deriving Repr, DecidableEq, Inhabited

/-- A namespace declaration attribute. `pfx = none` declares the default
    namespace; `uri = ""` there undeclares it (NS §6.2). -/
structure NamespaceDecl where
  pfx : Option String
  uri : String
  deriving Repr, DecidableEq, Inhabited

/-- An attribute other than a namespace declaration. -/
structure Attribute where
  qname : QName
  name : ExpandedName
  value : String
  deriving Repr, DecidableEq, Inhabited

mutual
/-- An element `[39]`. -/
inductive Element where
  | mk (qname : QName) (name : ExpandedName) (namespaces : List NamespaceDecl)
      (attributes : List Attribute) (children : List Node)

/-- Content `[43]`, and the comments and processing instructions of the prolog. -/
inductive Node where
  | element (element : Element)
  | text (value : String)
  | cdata (value : String)
  | comment (value : String)
  | pi (target data : String)
end

deriving instance Repr, BEq for Element, Node

instance : Inhabited Element := ⟨.mk default default [] [] []⟩

namespace Element
def qname : Element → QName | .mk q _ _ _ _ => q
def name : Element → ExpandedName | .mk _ n _ _ _ => n
def namespaces : Element → List NamespaceDecl | .mk _ _ ns _ _ => ns
def attributes : Element → List Attribute | .mk _ _ _ as _ => as
def children : Element → List Node | .mk _ _ _ _ cs => cs
end Element

/-- A document `[1]`. -/
structure Document where
  xmlDecl : Option XmlDecl
  doctype : Option Doctype
  /-- Comments and processing instructions before the root element. -/
  prolog : List Node
  root : Element
  /-- Comments and processing instructions after the root element. -/
  epilog : List Node
  deriving Repr, Inhabited

/-! ## Reserved namespace names (NS §3) -/

def xmlNamespace : String := "http://www.w3.org/XML/1998/namespace"
def xmlnsNamespace : String := "http://www.w3.org/2000/xmlns/"

/-! ## Errors

Every well-formedness or namespace constraint the parser checks has a kind;
`unsupported…` kinds mark inputs that are well formed but outside the
implemented profile. `offset` counts code points of the decoded,
line-end-normalized input (bytes for decoding errors). -/

inductive ErrorKind where
  | invalidUtf8
  | unsupportedEncoding (name : String)
  | invalidChar
  | expected (what : String)
  | invalidName
  | invalidXmlDecl
  | invalidComment
  | reservedPiTarget
  | invalidReference
  | undeclaredEntity (name : String)
  | ltInAttributeValue
  | duplicateAttribute (name : String)
  | mismatchedEndTag (expected found : String)
  | cdataEndInContent
  | unexpectedEnd
  | trailingContent
  | depthLimit
  | unsupportedInternalSubset
  | invalidQName (name : String)
  | undeclaredPrefix (pfx : String)
  | reservedPrefix (pfx : String)
  | emptyPrefixedDeclaration (pfx : String)
  | duplicateExpandedAttribute (ns localPart : String)
  | fuelExhausted
  deriving Repr, DecidableEq, Inhabited

structure Error where
  kind : ErrorKind
  offset : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Resource bounds of the parser. -/
structure Limits where
  /-- The greatest element nesting depth accepted. -/
  maxDepth : Nat := 256
  deriving Repr, Inhabited

end Silmaril.Formats.Xml
