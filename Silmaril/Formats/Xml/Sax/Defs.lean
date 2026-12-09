module

public import Silmaril.Formats.Xml.Syntax.Defs

/-! # Structural XML events

The validator sees only nesting, name pairs and the single-root rule. Names,
namespace bindings and leaf values are opaque payloads at this layer.
-/

@[expose] public section

namespace Silmaril.Formats.Xml.Sax

/-- A close must agree both as written and after namespace expansion. -/
structure Key where
  qname : QName
  name : ExpandedName
  deriving Repr, DecidableEq

structure Tag where
  key : Key
  namespaces : List NamespaceDecl
  attributes : List Attribute
  deriving Repr, DecidableEq

def Tag.element (t : Tag) (children : List Node) : Element :=
  .mk t.key.qname t.key.name t.namespaces t.attributes children

inductive Leaf where
  | text (value : String)
  | cdata (value : String)
  | comment (value : String)
  | pi (target data : String)
  deriving Repr, DecidableEq

def Leaf.node : Leaf → Node
  | .text v => .text v
  | .cdata v => .cdata v
  | .comment v => .comment v
  | .pi t d => .pi t d

inductive Event where
  | start (tag : Tag)
  | stop (key : Key)
  | leaf (value : Leaf)
  deriving Repr, DecidableEq

/-- The AST does not locate the doctype among the prolog nodes. -/
structure Stream where
  xmlDecl : Option XmlDecl
  doctype : Option Doctype
  events : List Event
  deriving Repr, DecidableEq

def isMisc : Node → Bool
  | .comment _ | .pi .. => true
  | _ => false

/-- Only comments and processing instructions can surround the root. -/
def Supported (d : Document) : Prop :=
  d.prolog.all isMisc ∧ d.epilog.all isMisc

/-- Prepend a forest in document order without repeated concatenation. -/
def emitOnto : List Node → List Event → List Event
  | [], tail => tail
  | .element (.mk q n ns attrs kids) :: xs, tail =>
    .start ⟨⟨q, n⟩, ns, attrs⟩ :: emitOnto kids (.stop ⟨q, n⟩ :: emitOnto xs tail)
  | .text v :: xs, tail => .leaf (.text v) :: emitOnto xs tail
  | .cdata v :: xs, tail => .leaf (.cdata v) :: emitOnto xs tail
  | .comment v :: xs, tail => .leaf (.comment v) :: emitOnto xs tail
  | .pi t d :: xs, tail => .leaf (.pi t d) :: emitOnto xs tail

def emitFragment (ns : List Node) : List Event := emitOnto ns []

def emit (d : Document) : Stream :=
  ⟨d.xmlDecl, d.doctype, emitOnto d.prolog (emitFragment (.element d.root :: d.epilog))⟩

inductive Phase where
  | fragment | before | after
  deriving Repr, DecidableEq

/-- Innermost key first. The phase changes when the root opens. -/
structure Shape where
  phase : Phase
  stack : List Key := []
  deriving Repr, DecidableEq

inductive Fault where
  | strayStop (found : Key)
  | mismatch (expected found : Key)
  | unclosed (expected : Key)
  | missingRoot | extraRoot | outsideText
  deriving Repr, DecidableEq

def Shape.step (s : Shape) : Event → Except Fault Shape
  | .start t =>
    if s.phase = .after ∧ s.stack = [] then .error .extraRoot
    else .ok ⟨if s.phase = .before then .after else s.phase, t.key :: s.stack⟩
  | .stop k =>
    match s.stack with
    | [] => .error (.strayStop k)
    | top :: rest =>
      if top = k then .ok ⟨s.phase, rest⟩ else .error (.mismatch top k)
  | .leaf l =>
    if s.phase = .fragment ∨ s.stack ≠ [] ∨ isMisc l.node then .ok s
    else .error .outsideText

def Shape.finish : Shape → Except Fault Unit
  | ⟨_, k :: _⟩ => .error (.unclosed k)
  | ⟨.before, []⟩ => .error .missingRoot
  | ⟨_, []⟩ => .ok ()

def Shape.checkFrom (s : Shape) : List Event → Except Fault Unit
  | [] => s.finish
  | e :: es => (s.step e).bind fun next => next.checkFrom es

def check (phase : Phase) (es : List Event) : Except Fault Unit :=
  Shape.checkFrom ⟨phase, []⟩ es

def Balanced (es : List Event) : Prop := check .fragment es = .ok ()

def WellFormed (s : Stream) : Prop := check .before s.events = .ok ()

/-- Reconstruction keeps completed siblings in reverse order in each frame. -/
structure Builder where
  parents : List (Tag × List Node) := []
  rev : List Node := []

/-- Only used on checked events. No recovery is attempted by the public readers. -/
def Builder.step (b : Builder) : Event → Builder
  | .start t => ⟨(t, b.rev) :: b.parents, []⟩
  | .leaf l => ⟨b.parents, l.node :: b.rev⟩
  | .stop _ =>
    match b.parents with
    | [] => b
    | (t, prev) :: rest => ⟨rest, .element (t.element b.rev.reverse) :: prev⟩

def forest (es : List Event) : List Node :=
  (es.foldl Builder.step {}).rev.reverse

/-- On checked document events the first element exists and is the only one. -/
def splitRoot (s : Stream) (pre : List Node) : List Node → Document
  | [] => default
  | .element root :: post => ⟨s.xmlDecl, s.doctype, pre.reverse, root, post⟩
  | n :: ns => splitRoot s (n :: pre) ns

def readFragment (es : List Event) : Except Fault (List Node) :=
  (check .fragment es).map fun _ => forest es

def read (s : Stream) : Except Fault Document :=
  (check .before s.events).map fun _ => splitRoot s [] (forest s.events)

end Silmaril.Formats.Xml.Sax
