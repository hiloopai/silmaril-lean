module

public import Silmaril.Parse.Html.Browser.Tokenize.Defs

/-!
# Browser HTML parsing (WHATWG HTML §13.2), a checked subset

`Silmaril.Parse.Html.Browser` parses HTML the way the WHATWG HTML Living Standard
says a browser does, for a stated subset, pinned at
<https://html.spec.whatwg.org/commit-snapshots/64e7a7220b68a4eb36b7506272b67b737f7b4de0/>.
It is separate from the bounded fragment grammar `Silmaril.Parse.Html`, which
rejects misnested input; this parser repairs it.

Every input gets one of three outcomes (`Outcome`):

* `parsed d`: `d` is the tree the standard's algorithm builds, restricted to the
  supported subset described below;
* `unsupported r`: the input reaches a feature this stage does not model
  (`Unsupported`: raw-text elements, foreign content, tables, `select`, `template`,
  `frameset`, processing instructions, most named character references, DOCTYPE
  identifiers, non-"in body" fragment contexts). A browser still builds a tree;
  this parser declines to guess it;
* `rejected r`: the input is outside the parser's own contract (`Rejection`):
  today only exhaustion of an internal step bound, which the bounds are chosen to
  rule out.

## Tree construction implemented (§13.2.6)

Insertion modes "initial", "before html", "before head", "in head" (void
metadata elements), "after head", "in body", "after body" and "after after body",
with the standard's implied `html`, `head` and `body` elements, end-tag handling,
implied end tags, the scopes, `p` closing, list items, headings, `form` pointer,
markers for `applet`, `marquee` and `object`, ruby, `option` and `optgroup`
outside `select`, void elements, the "any other end tag" steps,
reconstruction of active formatting elements with the Noah's Ark clause, and the
adoption agency algorithm (outer loop 8, inner loop counter 3) without a parser
sanitizer configuration. Foster parenting cannot arise because `table` is
unsupported. Quirks mode is not tracked: in the supported subset it only affects
`table`. Parse errors are not reported. Scripting is not modelled; `noscript` is
unsupported in both scripting modes.

`Repair.closeToMatch` is a deliberately simplified, non-standard repair kept for
comparison: it has no list of active formatting elements, so formatting end tags
use the "any other end tag" steps and nothing is reconstructed or adopted.
`parseInput` always uses `Repair.standard`.

The fragment case (§13.2.8) is supported for HTML context elements whose reset
insertion mode is "in body" and whose tokenizer state is the data state.
-/

@[expose] public section

namespace Silmaril.Parse.Html.Browser

/-- A node of the parsed tree. Every element is in the HTML namespace. -/
inductive Node where
  /-- Local name (ASCII lowercase) and attributes in source order, first
  occurrence of each name kept. -/
  | element (name : String) (attributes : List (String × String)) (children : List Node)
  /-- Maximal text: adjacent character insertions are merged. -/
  | text (data : String)
  | comment (data : String)
  /-- A DOCTYPE; only at document level. Identifiers are empty in this stage. -/
  | doctype (name publicId systemId : String)
  deriving Repr

mutual
/-- Structural decidable equality (nested inductives get no derived instance). -/
def Node.decEq : (a b : Node) → Decidable (a = b)
  | .element n a c, .element n' a' c' =>
      if hn : n = n' then
        if ha : a = a' then
          match Node.decEqList c c' with
          | isTrue hc => isTrue (by subst hn ha hc; rfl)
          | isFalse hc => isFalse (by intro h; cases h; exact hc rfl)
        else isFalse (by intro h; cases h; exact ha rfl)
      else isFalse (by intro h; cases h; exact hn rfl)
  | .text d, .text d' =>
      if h : d = d' then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .comment d, .comment d' =>
      if h : d = d' then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .doctype n p s, .doctype n' p' s' =>
      if h : n = n' ∧ p = p' ∧ s = s' then isTrue (by obtain ⟨rfl, rfl, rfl⟩ := h; rfl)
      else isFalse (by intro e; cases e; exact h ⟨rfl, rfl, rfl⟩)
  | .element .., .text _ | .element .., .comment _ | .element .., .doctype .. => isFalse (by intro h; cases h)
  | .text _, .element .. | .text _, .comment _ | .text _, .doctype .. => isFalse (by intro h; cases h)
  | .comment _, .element .. | .comment _, .text _ | .comment _, .doctype .. => isFalse (by intro h; cases h)
  | .doctype .., .element .. | .doctype .., .text _ | .doctype .., .comment _ => isFalse (by intro h; cases h)

def Node.decEqList : (a b : List Node) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (by intro h; cases h)
  | _ :: _, [] => isFalse (by intro h; cases h)
  | x :: xs, y :: ys =>
      match Node.decEq x y, Node.decEqList xs ys with
      | isTrue h, isTrue t => isTrue (by rw [h, t])
      | isFalse h, _ => isFalse (by intro e; cases e; exact h rfl)
      | _, isFalse t => isFalse (by intro e; cases e; exact t rfl)
end

instance : DecidableEq Node := Node.decEq

/-- The children of the `Document` node, or of the fragment's context element. -/
structure Document where
  children : List Node
  deriving DecidableEq, Repr

/-- The browser parse result exported for comparison with other markup parsers. -/
abbrev NormalizedDocument := Document

/-- Where the input is parsed: a whole document, or the children of a context
element named by its HTML local name (`innerHTML`-style fragment parsing). -/
inductive InputContext where
  | document
  | fragment (contextElement : String)
  deriving DecidableEq, Repr

/-- Inputs outside this parser's own contract. -/
inductive Rejection where
  /-- An internal step bound ran out. -/
  | resourceBound
  deriving DecidableEq, Repr

inductive Outcome (α : Type) where
  | parsed (value : α)
  | unsupported (reason : Unsupported)
  | rejected (reason : Rejection)
  deriving DecidableEq, Repr

/-- Error repair for misnested formatting elements. -/
inductive Repair where
  /-- The standard: active formatting elements and the adoption agency algorithm. -/
  | standard
  /-- Simplified, not the standard: formatting elements are ordinary elements. -/
  | closeToMatch
  deriving DecidableEq, Repr

namespace Tree

/-! ## Element categories (§13.2.4.2, §13.2.6.3) -/

def special : List String :=
  ["address", "applet", "area", "article", "aside", "base", "basefont", "bgsound",
   "blockquote", "body", "br", "button", "caption", "center", "col", "colgroup",
   "dd", "details", "dir", "div", "dl", "dt", "embed", "fieldset", "figcaption",
   "figure", "footer", "form", "frame", "frameset", "h1", "h2", "h3", "h4", "h5",
   "h6", "head", "header", "hgroup", "hr", "html", "iframe", "img", "input",
   "keygen", "li", "link", "listing", "main", "marquee", "menu", "meta", "nav",
   "noembed", "noframes", "noscript", "object", "ol", "p", "param", "plaintext",
   "pre", "script", "search", "section", "select", "source", "style", "summary",
   "table", "tbody", "td", "template", "textarea", "tfoot", "th", "thead", "title",
   "tr", "track", "ul", "wbr", "xmp"]

def formatting : List String :=
  ["a", "b", "big", "code", "em", "font", "i", "nobr", "s", "small", "strike",
   "strong", "tt", "u"]

def impliedEnd : List String :=
  ["dd", "dt", "li", "optgroup", "option", "p", "rb", "rp", "rt", "rtc"]

def headings : List String := ["h1", "h2", "h3", "h4", "h5", "h6"]

/-- The "has an element in scope" boundary (HTML namespace part). -/
def defaultScope : List String :=
  ["applet", "caption", "html", "table", "td", "th", "marquee", "object", "select",
   "template"]

def listItemScope : List String := "ol" :: "ul" :: defaultScope

def buttonScope : List String := "button" :: defaultScope

def closesP : List String :=
  ["address", "article", "aside", "blockquote", "center", "details", "dialog",
   "dir", "div", "dl", "fieldset", "figcaption", "figure", "footer", "header",
   "hgroup", "main", "menu", "nav", "ol", "p", "search", "section", "summary", "ul"]

def blockEnd : List String :=
  ["address", "article", "aside", "blockquote", "button", "center", "details",
   "dialog", "dir", "div", "dl", "fieldset", "figcaption", "figure", "footer",
   "header", "hgroup", "listing", "main", "menu", "nav", "ol", "pre", "search",
   "section", "select", "summary", "ul"]

def headVoid : List String := ["base", "basefont", "bgsound", "link", "meta"]

def rawText : List String :=
  ["title", "textarea", "style", "xmp", "iframe", "noembed", "noframes", "noscript",
   "script", "plaintext"]

def tableParts : List String :=
  ["caption", "col", "colgroup", "frame", "head", "tbody", "td", "tfoot", "th",
   "thead", "tr"]

/-- A start tag this stage does not model, with the reason. -/
def unsupportedStart (name : String) : Option Unsupported :=
  if rawText.contains name then some (.rawText name)
  else if name == "svg" || name == "math" then some (.foreignContent name)
  else if name == "table" then some .table
  else if name == "select" then some .select
  else if name == "template" then some .template
  else if name == "frameset" then some .frameset
  else none

/-! ## The node arena

Nodes live in an array indexed by `Nat`; index 0 is the `Document`. Children are
listed in order, and each node records its parent so that moves (the adoption
agency algorithm reparents nodes) detach first. -/

inductive Kind where
  | document
  | element (name : String) (attributes : List (String × String))
  | text (data : String)
  | comment (data : String)
  | doctype (name : String)

structure Slot where
  kind : Kind
  parent : Option Nat := none
  children : List Nat := []

/-- An entry in the list of active formatting elements. -/
inductive Entry where
  | marker
  /-- An element with the token it was created from. -/
  | element (id : Nat) (name : String) (attributes : List (String × String))

inductive Mode where
  | initial | beforeHtml | beforeHead | inHead | afterHead | inBody | afterBody
  | afterAfterBody
  deriving DecidableEq

/-- Parser state. The stack of open elements and the list of active formatting
elements are lists whose head is the most recent entry (the current node). -/
structure State where
  nodes : Array Slot := #[{ kind := .document }]
  stack : List Nat := []
  active : List Entry := []
  mode : Mode := .initial
  head : Option Nat := none
  /-- The form element pointer; `some 0` stands for a form context element. -/
  form : Option Nat := none
  /-- Set after `pre`/`listing`: a following LF token is ignored. -/
  skipNewline : Bool := false
  fragment : Bool := false
  repair : Repair := .standard

def emptySlot : Slot := { kind := .document }

def Entry.id? : Entry → Option Nat
  | .marker => none
  | .element id _ _ => some id

namespace State

def slot (s : State) (id : Nat) : Slot := s.nodes.getD id emptySlot

def name (s : State) (id : Nat) : String :=
  match (s.slot id).kind with
  | .element n _ => n
  | _ => ""

def modify (s : State) (id : Nat) (f : Slot → Slot) : State :=
  { s with nodes := s.nodes.modify id f }

def create (s : State) (kind : Kind) : Nat × State :=
  (s.nodes.size, { s with nodes := s.nodes.push { kind } })

def detach (s : State) (child : Nat) : State :=
  match (s.slot child).parent with
  | none => s
  | some p =>
      let s := s.modify p fun sl => { sl with children := sl.children.filter (· != child) }
      s.modify child fun sl => { sl with parent := none }

/-- Append `child` to `parent`, detaching it from any previous parent. -/
def append (s : State) (parent child : Nat) : State :=
  let s := s.detach child
  let s := s.modify child fun sl => { sl with parent := some parent }
  s.modify parent fun sl => { sl with children := sl.children ++ [child] }

def current (s : State) : Nat := s.stack.headD 0

def currentName (s : State) : String := s.name s.current

/-- "Insert a character": merge with a preceding text node. -/
def insertChar (s : State) (c : Char) : State :=
  let parent := s.current
  match (s.slot parent).children.getLast? with
  | some last =>
      match (s.slot last).kind with
      | .text data => s.modify last fun sl => { sl with kind := .text (data.push c) }
      | _ =>
          let (id, s) := s.create (.text (String.singleton c))
          s.append parent id
  | none =>
      let (id, s) := s.create (.text (String.singleton c))
      s.append parent id

def insertCommentAt (s : State) (parent : Nat) (data : String) : State :=
  let (id, s) := s.create (.comment data)
  s.append parent id

def insertComment (s : State) (data : String) : State := s.insertCommentAt s.current data

/-- "Insert an HTML element" at the current node and push it. -/
def insertElement (s : State) (name : String) (attributes : List (String × String)) :
    Nat × State :=
  let (id, s) := s.create (.element name attributes)
  let s := s.append s.current id
  (id, { s with stack := id :: s.stack })

def insert (s : State) (name : String) (attributes : List (String × String)) : State :=
  (s.insertElement name attributes).2

def pop (s : State) : State := { s with stack := s.stack.drop 1 }

/-- Insert and immediately pop: void elements. -/
def insertVoid (s : State) (name : String) (attributes : List (String × String)) : State :=
  (s.insert name attributes).pop

/-! ### The stack of open elements -/

/-- "Has an element in a specific scope": the first node from the current node
that satisfies `target`, before any node named in `boundary`. -/
def inScopeBy (s : State) (target : Nat → Bool) (boundary : List String) : Bool :=
  go s.stack
where
  go : List Nat → Bool
    | [] => false
    | n :: rest => if target n then true else if boundary.contains (s.name n) then false else go rest

def inScope (s : State) (name : String) (boundary : List String := defaultScope) : Bool :=
  s.inScopeBy (fun n => s.name n == name) boundary

def popUntilName (s : State) (pred : String → Bool) : State :=
  { s with stack := (s.stack.dropWhile (fun n => !pred (s.name n))).drop 1 }

def popUntil (s : State) (name : String) : State := s.popUntilName (· == name)

def popUntilId (s : State) (id : Nat) : State :=
  { s with stack := (s.stack.dropWhile (· != id)).drop 1 }

/-- "Generate implied end tags", except for elements named `except`. -/
def generateImplied (s : State) (except : String := "") : State :=
  { s with stack := s.stack.dropWhile fun n =>
      let m := s.name n
      impliedEnd.contains m && m != except }

def closeP (s : State) : State := (s.generateImplied "p").popUntil "p"

def closePIfInButtonScope (s : State) : State :=
  if s.inScope "p" buttonScope then s.closeP else s

def onStack (s : State) (id : Nat) : Bool := s.stack.contains id

/-! ### The list of active formatting elements -/

def inActive (s : State) (id : Nat) : Bool := s.active.any (·.id? == some id)

def removeActive (s : State) (id : Nat) : State :=
  { s with active := s.active.filter (·.id? != some id) }

def sameAttributes (a b : List (String × String)) : Bool :=
  a.length == b.length && a.all (b.contains ·)

/-- Push with the Noah's Ark clause: at most three equal entries after the last
marker; the earliest is removed. -/
def pushActive (s : State) (id : Nat) (name : String) (attributes : List (String × String)) :
    State :=
  let recent := s.active.takeWhile (fun e => match e with | .marker => false | _ => true)
  let same := recent.filter fun e => match e with
    | .element _ n a => n == name && sameAttributes a attributes
    | .marker => false
  let active :=
    if 3 ≤ same.length then
      match same.getLast? with
      | some (.element earliest _ _) => s.active.filter (·.id? != some earliest)
      | _ => s.active
    else s.active
  { s with active := .element id name attributes :: active }

/-- "Reconstruct the active formatting elements". -/
def reconstruct (s : State) : State :=
  let stale := s.active.takeWhile fun e => match e with
    | .element id _ _ => !s.onStack id
    | .marker => false
  let kept := s.active.drop stale.length
  let (fresh, s) := stale.reverse.foldl (init := ([], s)) fun (fresh, s) e =>
    match e with
    | .element _ name attributes =>
        let (id, s) := s.insertElement name attributes
        (.element id name attributes :: fresh, s)
    | .marker => (fresh, s)
  { s with active := fresh ++ kept }

def clearToMarker (s : State) : State :=
  { s with active := (s.active.dropWhile fun e => match e with
      | .marker => false
      | _ => true).drop 1 }

/-- The last formatting element named `name` after the last marker. -/
def lastActive? (s : State) (name : String) : Option Entry :=
  go s.active
where
  go : List Entry → Option Entry
    | [] => none
    | .marker :: _ => none
    | e@(.element _ n _) :: rest => if n == name then some e else go rest

/-- The "any other end tag" steps of "in body". -/
def anyOtherEnd (s : State) (name : String) : State :=
  go s.stack
where
  go : List Nat → State
    | [] => s
    | n :: rest =>
        if s.name n == name then ((s.generateImplied name).popUntilId n)
        else if special.contains (s.name n) then s
        else go rest

/-! ### The adoption agency algorithm (§13.2.6.4.7) -/

/-- Where `newElement` goes in the list of active formatting elements. -/
inductive Bookmark where
  | atFormatting
  | after (id : Nat)

/-- Replace every occurrence of `old` by `new` in a list of element ids. -/
def replaceId (old new : Nat) (l : List Nat) : List Nat := l.map fun n => if n == old then new else n

def replaceEntry (old new : Nat) (l : List Entry) : List Entry :=
  l.map fun e => match e with
    | .element id n a => if id == old then .element new n a else e
    | .marker => e

/-- Insert `entry` chronologically after the entry for `id` (head-first list:
just before it). -/
def insertAfterEntry (id : Nat) (entry : Entry) : List Entry → List Entry
  | [] => [entry]
  | e :: rest => if e.id? == some id then entry :: e :: rest else e :: insertAfterEntry id entry rest

/-- The inner loop: `between` lists the stack entries strictly between
`furthestBlock` and `formattingElement`, going up from `furthestBlock`. -/
def innerLoop (counter : Nat) (lastNode : Nat) (bookmark : Bookmark) (moved : Bool) :
    List Nat → State → Nat × Bookmark × State
  | [], s => (lastNode, bookmark, s)
  | node :: rest, s =>
      let counter := counter + 1
      let s := if 3 < counter && s.inActive node then s.removeActive node else s
      match s.active.find? (·.id? == some node) with
      | some (.element _ name attributes) =>
          let (fresh, s) := s.create (.element name attributes)
          let s := { s with
            active := replaceEntry node fresh s.active,
            stack := replaceId node fresh s.stack }
          let (bookmark, moved) := if moved then (bookmark, moved) else (.after fresh, true)
          let s := s.append fresh lastNode
          innerLoop counter fresh bookmark moved rest s
      | _ =>
          innerLoop counter lastNode bookmark moved rest
            { s with stack := s.stack.filter (· != node) }

/-- One outer-loop iteration; `none` means the algorithm returns. -/
def adoptOnce (s : State) (subject : String) : Option State × Bool :=
  match s.lastActive? subject with
  | none => (some (s.anyOtherEnd subject), false)
  | some .marker => (some s, false)
  | some (.element fe feName feAttributes) =>
    if !s.onStack fe then (some (s.removeActive fe), false)
    else if !s.inScopeBy (· == fe) defaultScope then (some s, false)
    else
      let below := s.stack.takeWhile (· != fe)
      let above := (s.stack.dropWhile (· != fe)).drop 1
      match (below.filter fun n => special.contains (s.name n)).getLast? with
      | none => (some ((s.popUntilId fe).removeActive fe), false)
      | some fb =>
          let commonAncestor := above.headD 0
          let between := ((below.dropWhile (· != fb)).drop 1)
          let (lastNode, bookmark, s) := innerLoop 0 fb .atFormatting false between s
          let s := s.append commonAncestor lastNode
          let (fresh, s) := s.create (.element feName feAttributes)
          let s := (s.slot fb).children.foldl (fun s c => s.append fresh c) s
          let s := s.append fb fresh
          let entry : Entry := .element fresh feName feAttributes
          let active := match bookmark with
            | .atFormatting => replaceEntry fe fresh s.active
            | .after id => insertAfterEntry id entry (s.active.filter (·.id? != some fe))
          let stack := (s.stack.filter (· != fe)).flatMap fun n =>
            if n == fb then [fresh, fb] else [n]
          (some { s with active, stack }, true)

/-- The adoption agency algorithm for an end tag (or implied end) `subject`. -/
def adopt (s : State) (subject : String) : State :=
  if s.currentName == subject && !s.inActive s.current then s.pop
  else loop 8 s
where
  loop : Nat → State → State
    | 0, s => s
    | n + 1, s =>
        match s.adoptOnce subject with
        | (some s, true) => loop n s
        | (some s, false) => s
        | (none, _) => s

/-! ### Output -/

/-- Read back the subtree at `id`; `fuel` bounds the depth (node count suffices). -/
def toNodes (s : State) : Nat → Nat → List Node
  | 0, _ => []
  | fuel + 1, id =>
      let sl := s.slot id
      let kids := sl.children.flatMap (s.toNodes fuel)
      match sl.kind with
      | .element n a => [.element n a kids]
      | .text d => [.text d]
      | .comment d => [.comment d]
      | .doctype n => [.doctype n "" ""]
      | .document => kids

def childrenOf (s : State) (id : Nat) : List Node :=
  (s.slot id).children.flatMap (s.toNodes s.nodes.size)

end State

/-! ## Insertion modes -/

/-- Why processing stopped early. -/
inductive Halt where
  | unsupported (reason : Unsupported)
  | resourceBound

abbrev Step := Except Halt State

def isWsChar (c : Char) : Bool := Tokenize.isWs c

open State

/-- Rules for "in body" (§13.2.6.4.7), minus the reprocessing cases handled by
`process`. -/
def inBody (s : State) : Token → Step
  | .character c =>
      if c.toNat == 0 then pure s else pure (s.reconstruct.insertChar c)
  | .comment d => pure (s.insertComment d)
  | .doctype _ => pure s
  | .startTag "html" attributes _ =>
      match s.stack.getLast? with
      | some root => pure <| s.modify root fun sl => match sl.kind with
          | .element n old =>
              { sl with kind := .element n (old ++ attributes.filter fun (k, _) =>
                  !old.any (·.1 == k)) }
          | _ => sl
      | none => pure s
  | .startTag "body" attributes _ =>
      match s.stack.reverse with
      | _ :: body :: _ =>
          if s.name body != "body" then pure s
          else pure <| s.modify body fun sl => match sl.kind with
            | .element n old =>
                { sl with kind := .element n (old ++ attributes.filter fun (k, _) =>
                    !old.any (·.1 == k)) }
            | _ => sl
      | _ => pure s
  | .startTag name attributes _ =>
      match unsupportedStart name with
      | some r => throw (.unsupported r)
      | none =>
      if headVoid.contains name then pure (s.insertVoid name attributes)
      else if closesP.contains name then pure (s.closePIfInButtonScope.insert name attributes)
      else if headings.contains name then
        let s := s.closePIfInButtonScope
        let s := if headings.contains s.currentName then s.pop else s
        pure (s.insert name attributes)
      else if name == "pre" || name == "listing" then
        pure { s.closePIfInButtonScope.insert name attributes with skipNewline := true }
      else if name == "form" then
        if s.form.isSome then pure s
        else
          let (id, s) := s.closePIfInButtonScope.insertElement name attributes
          pure { s with form := some id }
      else if name == "li" || name == "dd" || name == "dt" then
        let sameItem (m : String) : Bool :=
          if name == "li" then m == "li" else m == "dd" || m == "dt"
        let rec loop : List Nat → State
          | [] => s
          | n :: rest =>
              let m := s.name n
              if sameItem m then (s.generateImplied m).popUntil m
              else if special.contains m && !["address", "div", "p"].contains m then s
              else loop rest
        pure ((loop s.stack).closePIfInButtonScope.insert name attributes)
      else if name == "button" then
        let s := if s.inScope "button" then (s.generateImplied).popUntil "button" else s
        pure (s.reconstruct.insert name attributes)
      else if name == "a" then
        match s.repair, s.lastActive? "a" with
        | .standard, some (.element existing _ _) =>
            let s := s.adopt "a"
            let s := s.removeActive existing
            let s := { s with stack := s.stack.filter (· != existing) }
            let (id, s) := s.reconstruct.insertElement name attributes
            pure (s.pushActive id name attributes)
        | .standard, _ =>
            let (id, s) := s.reconstruct.insertElement name attributes
            pure (s.pushActive id name attributes)
        | .closeToMatch, _ => pure (s.insert name attributes)
      else if name == "nobr" then
        match s.repair with
        | .standard =>
            let s := s.reconstruct
            let s := if s.inScope "nobr" then (s.adopt "nobr").reconstruct else s
            let (id, s) := s.insertElement name attributes
            pure (s.pushActive id name attributes)
        | .closeToMatch => pure (s.insert name attributes)
      else if formatting.contains name then
        match s.repair with
        | .standard =>
            let (id, s) := s.reconstruct.insertElement name attributes
            pure (s.pushActive id name attributes)
        | .closeToMatch => pure (s.insert name attributes)
      else if name == "applet" || name == "marquee" || name == "object" then
        let s := s.reconstruct.insert name attributes
        pure { s with active := .marker :: s.active }
      else if ["area", "br", "embed", "img", "keygen", "wbr", "input"].contains name then
        pure (s.reconstruct.insertVoid name attributes)
      else if ["param", "source", "track"].contains name then pure (s.insertVoid name attributes)
      else if name == "hr" then pure (s.closePIfInButtonScope.insertVoid name attributes)
      else if name == "image" then pure (s.reconstruct.insertVoid "img" attributes)
      else if name == "option" || name == "optgroup" then
        let s := if s.currentName == "option" then s.pop else s
        pure (s.reconstruct.insert name attributes)
      else if name == "rb" || name == "rtc" then
        let s := if s.inScope "ruby" then s.generateImplied else s
        pure (s.insert name attributes)
      else if name == "rp" || name == "rt" then
        let s := if s.inScope "ruby" then s.generateImplied "rtc" else s
        pure (s.insert name attributes)
      else if tableParts.contains name then pure s
      else pure (s.reconstruct.insert name attributes)
  | .endOfFile => pure s
  | .endTag "template" => pure s
  | .endTag name =>
      if blockEnd.contains name then
        if s.inScope name then pure ((s.generateImplied).popUntil name) else pure s
      else if name == "form" then
        let node := s.form
        let s := { s with form := none }
        match node with
        | some id =>
            if s.inScopeBy (· == id) defaultScope then
              let s := s.generateImplied
              pure { s with stack := s.stack.filter (· != id) }
            else pure s
        | none => pure s
      else if name == "p" then
        let s := if s.inScope "p" buttonScope then s else s.insert "p" []
        pure s.closeP
      else if name == "li" then
        if s.inScope "li" listItemScope then pure ((s.generateImplied "li").popUntil "li")
        else pure s
      else if name == "dd" || name == "dt" then
        if s.inScope name then pure ((s.generateImplied name).popUntil name) else pure s
      else if headings.contains name then
        if s.inScopeBy (fun n => headings.contains (s.name n)) defaultScope then
          pure ((s.generateImplied).popUntilName headings.contains)
        else pure s
      else if formatting.contains name then
        match s.repair with
        | .standard => pure (s.adopt name)
        | .closeToMatch => pure (s.anyOtherEnd name)
      else if name == "applet" || name == "marquee" || name == "object" then
        if s.inScope name then pure ((s.generateImplied).popUntil name).clearToMarker
        else pure s
      else if name == "br" then pure (s.reconstruct.insertVoid "br" [])
      else pure (s.anyOtherEnd name)
  | .unsupported r => throw (.unsupported r)
  | .exhausted => throw .resourceBound

/-- Is `t` a start tag named `n`? -/
def isStart (n : String) : Token → Bool
  | .startTag m _ _ => m == n
  | _ => false

def isEnd (names : List String) : Token → Bool
  | .endTag m => names.contains m
  | _ => false

def isWsToken : Token → Bool
  | .character c => isWsChar c
  | _ => false

/-- Dispatch a token on the insertion mode; `fuel` bounds reprocessing. -/
def process : Nat → State → Token → Step
  | 0, _, _ => throw .resourceBound
  | fuel + 1, s, t =>
    let again (s : State) := process fuel s t
    match t with
    | .unsupported r => throw (.unsupported r)
    | .exhausted => throw .resourceBound
    | _ =>
    match s.mode with
    | .initial =>
        match t with
        | .character c => if isWsChar c then pure s else again { s with mode := .beforeHtml }
        | .comment d => pure (s.insertCommentAt 0 d)
        | .doctype n =>
            let (id, s) := s.create (.doctype (n.getD ""))
            pure { s.append 0 id with mode := .beforeHtml }
        | _ => again { s with mode := .beforeHtml }
    | .beforeHtml =>
        match t with
        | .doctype _ => pure s
        | .comment d => pure (s.insertCommentAt 0 d)
        | .character c =>
            if isWsChar c then pure s
            else
              let (id, s) := s.create (.element "html" [])
              again { s.append 0 id with stack := [id], mode := .beforeHead }
        | .startTag "html" attributes _ =>
            let (id, s) := s.create (.element "html" attributes)
            pure { s.append 0 id with stack := [id], mode := .beforeHead }
        | .endTag n =>
            if ["head", "body", "html", "br"].contains n then
              let (id, s) := s.create (.element "html" [])
              again { s.append 0 id with stack := [id], mode := .beforeHead }
            else pure s
        | _ =>
            let (id, s) := s.create (.element "html" [])
            again { s.append 0 id with stack := [id], mode := .beforeHead }
    | .beforeHead =>
        match t with
        | .character c =>
            if isWsChar c then pure s
            else
              let (id, s) := s.insertElement "head" []
              again { s with head := some id, mode := .inHead }
        | .comment d => pure (s.insertComment d)
        | .doctype _ => pure s
        | .startTag "html" _ _ => inBody s t
        | .startTag "head" attributes _ =>
            let (id, s) := s.insertElement "head" attributes
            pure { s with head := some id, mode := .inHead }
        | .endTag n =>
            if ["head", "body", "html", "br"].contains n then
              let (id, s) := s.insertElement "head" []
              again { s with head := some id, mode := .inHead }
            else pure s
        | _ =>
            let (id, s) := s.insertElement "head" []
            again { s with head := some id, mode := .inHead }
    | .inHead =>
        let leave (_ : Unit) : Step := again { s.pop with mode := .afterHead }
        match t with
        | .character c => if isWsChar c then pure (s.insertChar c) else leave ()
        | .comment d => pure (s.insertComment d)
        | .doctype _ => pure s
        | .startTag "html" _ _ => inBody s t
        | .startTag "head" _ _ => pure s
        | .startTag n a _ =>
            if headVoid.contains n then pure (s.insertVoid n a)
            else if ["title", "noscript", "noframes", "style", "script"].contains n then
              throw (.unsupported (.rawText n))
            else if n == "template" then throw (.unsupported .template)
            else leave ()
        | .endTag "head" => pure { s.pop with mode := .afterHead }
        | .endTag n => if ["body", "html", "br"].contains n then leave () else pure s
        | _ => leave ()
    | .afterHead =>
        let leave (_ : Unit) : Step :=
          let (_, s) := s.insertElement "body" []
          again { s with mode := .inBody }
        match t with
        | .character c => if isWsChar c then pure (s.insertChar c) else leave ()
        | .comment d => pure (s.insertComment d)
        | .doctype _ => pure s
        | .startTag "html" _ _ => inBody s t
        | .startTag "body" a _ => pure { s.insert "body" a with mode := .inBody }
        | .startTag "frameset" _ _ => throw (.unsupported .frameset)
        | .startTag "head" _ _ => pure s
        | .startTag n a _ =>
            if headVoid.contains n then
              match s.head with
              | some h =>
                  let s' := { s with stack := h :: s.stack }.insertVoid n a
                  pure { s' with stack := s'.stack.filter (· != h) }
              | none => pure s
            else if ["noframes", "script", "style", "title"].contains n then
              throw (.unsupported (.rawText n))
            else if n == "template" then throw (.unsupported .template)
            else leave ()
        | .endTag n => if ["body", "html", "br"].contains n then leave () else pure s
        | _ => leave ()
    | .inBody =>
        match t with
        | .endTag "body" =>
            if s.inScope "body" then pure { s with mode := .afterBody } else pure s
        | .endTag "html" =>
            if s.inScope "body" then again { s with mode := .afterBody } else pure s
        | _ => inBody s t
    | .afterBody =>
        match t with
        | .character c => if isWsChar c then inBody s t else again { s with mode := .inBody }
        | .comment d => pure (s.insertCommentAt (s.stack.getLast?.getD 0) d)
        | .doctype _ => pure s
        | .startTag "html" _ _ => inBody s t
        | .endTag "html" => if s.fragment then pure s else pure { s with mode := .afterAfterBody }
        | _ => again { s with mode := .inBody }
    | .afterAfterBody =>
        match t with
        | .comment d => pure (s.insertCommentAt 0 d)
        | .doctype _ => inBody s t
        | .character c => if isWsChar c then inBody s t else again { s with mode := .inBody }
        | .startTag "html" _ _ => inBody s t
        | _ => again { s with mode := .inBody }

/-- Feed the token list to the tree builder, honouring the `pre`/`listing`
newline rule. -/
def build (s : State) : List Token → Step
  | [] => pure s
  | t :: rest => do
      let skip := s.skipNewline && t == .character '\n'
      let s := { s with skipNewline := false }
      let s ← if skip then pure s else process 8 s t
      build s rest

end Tree

/-- Fragment contexts this stage parses: HTML elements whose reset insertion mode
is "in body" and whose tokenizer state is the data state. -/
def fragmentContextSupported (context : String) : Bool :=
  !(["select", "td", "th", "tr", "tbody", "thead", "tfoot", "caption", "colgroup",
     "table", "template", "frameset", "html"].contains context ||
    Tree.rawText.contains context || context == "svg" || context == "math" ||
    context.toList.isEmpty || context.toList.any (fun c => c == ' ' || ('A' ≤ c && c ≤ 'Z')))

/-- The initial state for a context (§13.2.8 for fragments). -/
def Tree.initial (context : InputContext) (repair : Repair) : Option Tree.State :=
  match context with
  | .document => some { repair }
  | .fragment ctx =>
      if !fragmentContextSupported ctx then none
      else
        let s : Tree.State := { repair, fragment := true, mode := .inBody,
                                form := if ctx == "form" then some 0 else none }
        let (root, s) := s.create (.element "html" [])
        some { s.append 0 root with stack := [root] }

/-- Parse with an explicit repair strategy. -/
def parseInputWith (repair : Repair) (context : InputContext) (input : String) :
    Outcome NormalizedDocument :=
  match Tree.initial context repair with
  | none =>
      match context with
      | .fragment ctx => .unsupported (.fragmentContext ctx)
      | .document => .rejected .resourceBound
  | some s =>
      match Tree.build s (tokenize input) with
      | .error (.unsupported r) => .unsupported r
      | .error .resourceBound => .rejected .resourceBound
      | .ok s =>
          match context with
          | .document => .parsed ⟨s.childrenOf 0⟩
          | .fragment _ => .parsed ⟨s.childrenOf (s.stack.getLast?.getD 0)⟩

/-- Parse a document or a fragment with the standard's repair. -/
def parseInput (context : InputContext) (input : String) : Outcome NormalizedDocument :=
  parseInputWith .standard context input

def parseDocument (input : String) : Outcome NormalizedDocument := parseInput .document input

def parseFragment (context : String) (input : String) : Outcome NormalizedDocument :=
  parseInput (.fragment context) input

/-- Parse bytes as UTF-8. Invalid UTF-8 is `unsupported .encodingReplacement`:
a browser would decode it with U+FFFD replacement, which is not modelled yet. -/
def parseBytes (context : InputContext) (bytes : ByteArray) : Outcome NormalizedDocument :=
  match String.fromUTF8? bytes with
  | some text => parseInput context text
  | none => .unsupported .encodingReplacement

end Silmaril.Parse.Html.Browser
