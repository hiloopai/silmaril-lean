module

public import Silmaril.Markup.Compare.Defs

/-! # A portable HTML fragment subset

A small grammar of HTML fragments on which the two existing HTML parsers of
`Silmaril.Markup.Compare` agree for every member, not only on checked examples:

* the bounded fragment parser `Silmaril.Parse.Html.parse?` (relation `htmlRel`);
* the modelled WHATWG browser parser `Silmaril.Parse.Html.Browser.parseBytes`,
  fragment case, for every context element it supports in "in body"
  (`Browser.fragmentContextSupported`).

Neither parser is changed and no parser is added. Membership is a syntactic
condition on a tree (`Fragment`) and mentions neither parser.

## The subset

A `Tree` is text or an element with a name and children; there are no
attributes. `Fragment ts` holds when

* every element name is a `SafeTag`: ASCII lowercase letter first, then ASCII
  lowercase letters, digits or `-`, and not one of `bodyRuleNames`, the names
  the modelled "in body" insertion mode handles with a rule of its own (so
  `span`, `abbr`, `kbd`, `x-card` qualify; `p`, `div`, `b`, `a`, `br`, `li`,
  `table` do not);
* every text is non-empty and contains no `<`, `&`, CR or U+0000 (`textChar`);
* no two texts are adjacent siblings (both parsers return maximal text).

`render` writes the tree with every element as `<name>…</name>`, so no element
is void, implied or self-closing. `serialize` is its UTF-8 encoding.

## What is proved (`Thms`)

For every `Fragment ts` and every supported context `ctx`, both parsers accept
`serialize ts`, the two results project to the same `plainList ts` under the
comparison leaf's projections `htmlProj` and `browserProj`, so the bytes are
supported by `fragmentMeet ctx` with that unique result, and
`htmlBrowserComparison (.fragment ctx)` reports `.agree`.

This is not a conformance proof for arbitrary browsers, for the full HTML
syntax, for the document context or for XHTML. The browser side is the modelled
parser of `Silmaril.Parse.Html.Browser`; the theorem says nothing about inputs
outside `Fragment`, where the two parsers do differ (case folding, character
references, misnesting repair, attributes, void and special elements).
-/

@[expose] public section

namespace Silmaril.Markup.Compare.Portable

open Silmaril.Formats.Xml.Adapter

/-- The first character of a tag name: an ASCII lowercase letter. -/
def tagStartChar (c : Char) : Bool := 'a' ≤ c && c ≤ 'z'

/-- A later character of a tag name: ASCII lowercase letter, digit or `-`. -/
def tagRestChar (c : Char) : Bool := tagStartChar c || ('0' ≤ c && c ≤ '9') || c == '-'

/-- Names that the modelled "in body" insertion mode, or the dispatch before it,
treats with a rule of its own, for a start tag or an end tag. The lists are
the browser parser's own. -/
def bodyRuleNames : List String :=
  ["html", "body", "p", "pre", "listing", "form", "li", "dd", "dt", "button", "a",
   "nobr", "applet", "marquee", "object", "area", "br", "embed", "img", "keygen",
   "wbr", "input", "param", "source", "track", "hr", "image", "option", "optgroup",
   "rb", "rtc", "rp", "rt", "svg", "math", "table", "select", "template",
   "frameset"] ++
  Silmaril.Parse.Html.Browser.Tree.headVoid ++
  Silmaril.Parse.Html.Browser.Tree.closesP ++
  Silmaril.Parse.Html.Browser.Tree.headings ++
  Silmaril.Parse.Html.Browser.Tree.formatting ++
  Silmaril.Parse.Html.Browser.Tree.blockEnd ++
  Silmaril.Parse.Html.Browser.Tree.rawText ++
  Silmaril.Parse.Html.Browser.Tree.tableParts

/-- A tag name of the subset. -/
def SafeTag (name : String) : Bool :=
  (match name.toList with
   | c :: cs => tagStartChar c && cs.all tagRestChar
   | [] => false) &&
  !bodyRuleNames.contains name

/-- A text character of the subset: not `<`, `&`, CR or U+0000. -/
def textChar (c : Char) : Bool := c != '<' && c != '&' && c != '\r' && c.toNat != 0

/-- Trees of the subset. -/
inductive Tree where
  | text (chars : List Char)
  | element (name : String) (children : List Tree)

/-- Is the tree a text node? -/
def Tree.isText : Tree → Bool
  | .text _ => true
  | .element _ _ => false

mutual
/-- The subset's membership condition on a sibling list; `afterText` records
that the previous sibling was text. -/
def forestOk : Bool → List Tree → Bool
  | _, [] => true
  | afterText, t :: ts => itemOk afterText t && forestOk t.isText ts

/-- The membership condition on one sibling. -/
def itemOk : Bool → Tree → Bool
  | afterText, .text cs => !afterText && !cs.isEmpty && cs.all textChar
  | _, .element n cs => SafeTag n && forestOk false cs
end

/-- A fragment of the portable subset. -/
def Fragment (ts : List Tree) : Prop := forestOk false ts = true

instance (ts : List Tree) : Decidable (Fragment ts) := inferInstanceAs (Decidable (_ = _))

mutual
/-- The source text of a tree: every element as `<name>…</name>`. -/
def render : Tree → List Char
  | .text cs => cs
  | .element n cs => '<' :: n.toList ++ '>' :: renderList cs ++ '<' :: '/' :: n.toList ++ ['>']

def renderList : List Tree → List Char
  | [] => []
  | t :: ts => render t ++ renderList ts
end

/-- The UTF-8 bytes of a fragment. -/
def serialize (ts : List Tree) : Silmaril.Formats.Xml.Bytes :=
  (String.ofList (renderList ts)).toUTF8.toList

mutual
/-- The shared plain tree of a subset tree. -/
def plain : Tree → Plain
  | .text cs => .text (String.ofList cs)
  | .element n cs => .element n [] (plainList cs)

def plainList : List Tree → List Plain
  | [] => []
  | t :: ts => plain t :: plainList ts
end

mutual
/-- The bounded HTML parser's tree for a subset tree. -/
def htmlNode : Tree → Silmaril.Parse.Html.Node
  | .text cs => .text (String.ofList cs)
  | .element n cs => .element n [] (htmlNodes cs)

def htmlNodes : List Tree → List Silmaril.Parse.Html.Node
  | [] => []
  | t :: ts => htmlNode t :: htmlNodes ts
end

mutual
/-- The browser parser's tree for a subset tree. -/
def browserNode : Tree → Silmaril.Parse.Html.Browser.Node
  | .text cs => .text (String.ofList cs)
  | .element n cs => .element n [] (browserNodes cs)

def browserNodes : List Tree → List Silmaril.Parse.Html.Browser.Node
  | [] => []
  | t :: ts => browserNode t :: browserNodes ts
end

end Silmaril.Markup.Compare.Portable
