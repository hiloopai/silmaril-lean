module

public import Silmaril.Formats.Xml.Sax.Defs
public import Silmaril.Formats.Xml.Parser.Defs

/-! # Namespace processing on XML tokens

The lexer supplies names as written, normalized attributes with distinct
spellings, and decoded leaves. Empty-element tags supply two tokens.
-/

@[expose] public section

namespace Silmaril.Formats.Xml.Sax

inductive Token where
  | start (offset : Nat) (raw : String) (attrs : List (String × String))
  | stop (offset : Nat) (raw : String)
  | leaf (value : Leaf)
  deriving Repr, DecidableEq

def Tag.scope (t : Tag) (outer : Scope) : Scope :=
  t.namespaces.map (fun d => (d.pfx, d.uri)) ++ outer

/-- Resolve just this tag. Two units of fuel visit the header and empty child
    list. No descendant is needed to compute the inherited namespace scope. -/
def resolveTag (scope : Scope) (off : Nat) (raw : String) (attrs : List (String × String)) :
    Except Error Tag := do
  match ← resolveElement 2 scope (.element off raw attrs []) with
  | some (.mk q n ns as _) => return ⟨⟨q, n⟩, ns, as⟩
  | none => throw ⟨.invalidQName raw, off⟩

structure Frame where
  raw : String
  key : Key
  scope : Scope
  deriving Repr

def currentScope : List Frame → Scope
  | [] => initialScope
  | f :: _ => f.scope

/-- One normalized token in, one resolved event out. The caller handles
    document placement, depth limits and EOF. -/
def consume (stack : List Frame) : Token → Except Error (List Frame × Event)
  | .start off raw attrs => do
    let outer := currentScope stack
    let tag ← resolveTag outer off raw attrs
    return (⟨raw, tag.key, tag.scope outer⟩ :: stack, .start tag)
  | .stop off raw =>
    match stack with
    | [] => .error ⟨.expected "open element", off⟩
    | f :: rest =>
      if f.raw = raw then .ok (rest, .stop f.key)
      else .error ⟨.mismatchedEndTag f.raw raw, off⟩
  | .leaf l => .ok (stack, .leaf l)

/-- Batch observation of the token consumer. Returns the residual stack. -/
def consumeMany (stack : List Frame) : List Token → Except Error (List Frame × List Event)
  | [] => .ok (stack, [])
  | tok :: toks => do
    let (next, e) ← consume stack tok
    let (last, es) ← consumeMany next toks
    return (last, e :: es)

/-- Reference trace for comparing with the tree resolver. Raw trees have no
    stop offset, so both ends use the start offset. -/
def rawTokens : List RawNode → List Token
  | [] => []
  | .element off n as kids :: xs =>
    .start off n as :: rawTokens kids ++ .stop off n :: rawTokens xs
  | .text v :: xs => .leaf (.text v) :: rawTokens xs
  | .cdata v :: xs => .leaf (.cdata v) :: rawTokens xs
  | .comment v :: xs => .leaf (.comment v) :: rawTokens xs
  | .pi t d :: xs => .leaf (.pi t d) :: rawTokens xs

/-- Agreement at the raw token boundary with a whole XML document. -/
def RawAgreement (cs : List Char) (lim : Limits) (d : Document) : Prop :=
  ∃ raw last, (document lim).run ⟨cs, cs.length⟩ = .ok (raw, last) ∧
    d.xmlDecl = raw.xmlDecl ∧ d.doctype = raw.doctype ∧
    d.prolog = raw.prolog.map miscNode ∧ d.epilog = raw.epilog.map miscNode ∧
    consumeMany [] (rawTokens [raw.root]) = .ok ([], emitFragment [.element d.root])

end Silmaril.Formats.Xml.Sax
