module

public import Silmaril.Markup.Compare.Portable.Defs

/-! # Portable XHTML documents

A document form of the portable subset (`Silmaril.Markup.Compare.Portable`) that
the XML parser, the XHTML profile and the modelled browser parser all read to
the same plain tree, so that it is supported by the comparison leaf's
`documentMeet`.

## The document

`documentSource ts` is the fixed skeleton

```
<html xmlns="http://www.w3.org/1999/xhtml"><head></head><body>PAYLOAD</body></html>
```

with `renderList ts` as the payload, and `serializeDocument ts` is its UTF-8
encoding. The skeleton is what the browser's tree builder would otherwise
imply: the explicit `head` and `body` make the XML tree equal the browser's.
The root carries the XHTML namespace as a default namespace declaration, which
XML namespace processing turns into the namespace of every element and drops
from the attributes, and which the browser projection drops as an `xmlns`
attribute.

## The payload subset

`Payload ts` strengthens `Fragment ts` where XML and the XHTML profile need it:

* every element name is also in the XHTML 1.0 vocabulary
  (`Xhtml.vocabulary`); with `SafeTag` this leaves `abbr`, `acronym`, `bdo`,
  `cite`, `del`, `dfn`, `ins`, `isindex`, `kbd`, `label`, `legend`, `map`, `q`,
  `samp`, `span`, `sub`, `sup` and `var`;
* every text character is an XML `Char` (`Xml.isChar`, which also excludes the
  C0 controls other than tab and line feed) and is not `>`, so `]]>` cannot occur;
* elements nest at most `maxPayloadDepth` deep, so that with `html` and `body`
  the XML parser's default depth limit (256) is not reached.

There are no attributes, comments, character references, CDATA sections,
processing instructions, doctype or XML declaration, and no whitespace outside
`body`.
-/

@[expose] public section

namespace Silmaril.Markup.Compare.Portable

open Silmaril.Formats.Xml.Adapter

/-- An element name of the document payload. -/
def DocTag (name : String) : Bool :=
  SafeTag name && Silmaril.Formats.Xhtml.vocabulary.contains name

/-- A text character of the document payload. -/
def docTextChar (c : Char) : Bool := textChar c && c != '>' && Silmaril.Formats.Xml.isChar c

mutual
/-- The payload membership condition on a sibling list. -/
def docForestOk : Bool → List Tree → Bool
  | _, [] => true
  | afterText, t :: ts => docItemOk afterText t && docForestOk t.isText ts

def docItemOk : Bool → Tree → Bool
  | afterText, .text cs => !afterText && !cs.isEmpty && cs.all docTextChar
  | _, .element n cs => DocTag n && docForestOk false cs
end

mutual
/-- Element nesting depth of a sibling list (`0` for text only). -/
def depth : List Tree → Nat
  | [] => 0
  | t :: ts => max (depthOf t) (depth ts)

def depthOf : Tree → Nat
  | .text _ => 0
  | .element _ cs => depth cs + 1
end

/-- The greatest payload nesting depth: the payload's elements sit below `html`
and `body`, and the XML parser rejects depth 256. -/
def maxPayloadDepth : Nat := 254

/-- A payload of the portable document subset. -/
def Payload (ts : List Tree) : Prop := docForestOk false ts = true ∧ depth ts ≤ maxPayloadDepth

instance (ts : List Tree) : Decidable (Payload ts) := inferInstanceAs (Decidable (_ ∧ _))

/-- The opening skeleton, up to the payload. -/
def documentOpen : String :=
  "<html xmlns=\"http://www.w3.org/1999/xhtml\"><head></head><body>"

/-- The closing skeleton, after the payload. -/
def documentClose : String := "</body></html>"

/-- The source text of a portable document. -/
def documentSource (ts : List Tree) : List Char :=
  documentOpen.toList ++ renderList ts ++ documentClose.toList

/-- The UTF-8 bytes of a portable document. -/
def serializeDocument (ts : List Tree) : Silmaril.Formats.Xml.Bytes :=
  (String.ofList (documentSource ts)).toUTF8.toList

/-- The shared plain tree of a portable document. -/
def documentPlain (ts : List Tree) : List Plain :=
  [.element "html" [] [.element "head" [] [], .element "body" [] (plainList ts)]]

mutual
/-- The XML element of a payload tree, in the XHTML namespace. -/
def xmlNode : Tree → Silmaril.Formats.Xml.Node
  | .text cs => .text (String.ofList cs)
  | .element n cs => .element (.mk ⟨none, n⟩ ⟨some Silmaril.Formats.Xhtml.xhtmlNamespace, n⟩
      [] [] (xmlNodes cs))

def xmlNodes : List Tree → List Silmaril.Formats.Xml.Node
  | [] => []
  | t :: ts => xmlNode t :: xmlNodes ts
end

/-- The XML document the XML parser returns. -/
def xmlDocument (ts : List Tree) : Silmaril.Formats.Xml.Document where
  xmlDecl := none
  doctype := none
  prolog := []
  root := .mk ⟨none, "html"⟩ ⟨some Silmaril.Formats.Xhtml.xhtmlNamespace, "html"⟩
    [⟨none, Silmaril.Formats.Xhtml.xhtmlNamespace⟩] []
    [.element (.mk ⟨none, "head"⟩ ⟨some Silmaril.Formats.Xhtml.xhtmlNamespace, "head"⟩ [] [] []),
     .element (.mk ⟨none, "body"⟩ ⟨some Silmaril.Formats.Xhtml.xhtmlNamespace, "body"⟩ [] []
       (xmlNodes ts))]
  epilog := []

/-- The document the browser parser returns. -/
def browserDocument (ts : List Tree) : Silmaril.Parse.Html.Browser.Document :=
  ⟨[.element "html" [("xmlns", Silmaril.Formats.Xhtml.xhtmlNamespace)]
    [.element "head" [] [], .element "body" [] (browserNodes ts)]]⟩

end Silmaril.Markup.Compare.Portable
