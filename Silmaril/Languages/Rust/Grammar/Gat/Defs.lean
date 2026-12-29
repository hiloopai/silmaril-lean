module

public import Silmaril.Languages.Rust.Syntax.Gat.Defs
public import Silmaril.Languages.Rust.Grammar.AssociatedItem.Defs
public import Silmaril.Languages.Rust.Grammar.Generics
public import Silmaril.Languages.Rust.Grammar.Items
public import Silmaril.Languages.Rust.Grammar.ItemSequence
import Silmaril.Languages.Rust.Token.Group
import Silmaril.Languages.Rust.Token.Lex

namespace Silmaril.Languages.Rust.Grammar

private def expectedGat (eof : Nat) (ts : List TokenTree) (what : String) : Diagnostic :=
  ⟨.parse, .expected, ts.head?.elim ⟨eof, eof⟩ TokenTree.span, none, "expected " ++ what⟩

@[expose] public def gatAssociatedMode : GatMode → AssociatedItemMode
  | .declaration => .traitDecl
  | .assignment => .traitImpl

/-- A word in the name position is enough to commit; the identifier delegate
still validates it. A raw `type` head is not a GAT introducer. -/
@[expose] public def gatHead : List TokenTree → Option (Span × List TokenTree)
  | .leaf kw (.word "type") :: (name@(.leaf _ (.word _)) :: angle@(.leaf _ (.punct '<' _)) :: rest) =>
    some (kw, name :: angle :: rest)
  | _ => none

@[expose] public def gatBoundsEnd : TokenTree → Bool
  | .leaf _ (.word "where") | .leaf _ (.punct ';' _) => true
  | _ => false

@[expose] public def gatColon : List TokenTree → Bool
  | .leaf _ (.punct ':' _) :: _ => true
  | _ => false

/-- Reject only compound `==` and `=>`, not `=&` or other adjacent RHS tokens. -/
@[expose] public def gatEquals : List TokenTree → Option (Span × List TokenTree)
  | .leaf _ (.punct '=' .joint) :: .leaf _ (.punct '=' _) :: _
  | .leaf _ (.punct '=' .joint) :: .leaf _ (.punct '>' _) :: _ => none
  | .leaf eq (.punct '=' _) :: rest => some (eq, rest)
  | _ => none

@[expose] public def gatSemi : List TokenTree → Option (Span × List TokenTree)
  | .leaf semi (.punct ';' _) :: rest => some (semi, rest)
  | _ => none

private def requireGat {α : Type} (eof : Nat) (ts : List TokenTree) (what : String) :
    Option α → Except Diagnostic α
  | some value => .ok value
  | none => .error (expectedGat eof ts what)

private def parseGatBounds (eof : Nat) (ts : List TokenTree) :=
  if gatColon ts then (parseTypeBoundsPrefix eof gatBoundsEnd ts).map (fun (b, tail) => (some b, tail))
  else .ok (none, ts)

private def parseGatTail (eof : Nat) (mode : GatMode) (ts : List TokenTree) :
    Except Diagnostic (GatTail mode × List TokenTree) :=
  match mode with
  | .declaration => do
    let (bounds, afterBounds) ← parseGatBounds eof ts
    let (clause, afterWhere) ← parseWhereClausePrefix eof afterBounds
    let (semi, rest) ← requireGat eof afterWhere ";" (gatSemi afterWhere)
    return (.required bounds clause semi, rest)
  | .assignment => do
    let (eq, afterEq) ← requireGat eof ts "=" (gatEquals ts)
    let (rhs, afterTy) ← parseTyPrefix eof afterEq
    let (clause, afterWhere) ← parseWhereClausePrefix eof afterTy
    let (semi, rest) ← requireGat eof afterWhere ";" (gatSemi afterWhere)
    return (.assigned eq rhs clause semi, rest)

public def parseGatMemberPrefix (mode : GatMode) (eof : Nat) (attrs : List Attribute)
    (ts : List TokenTree) : Except Diagnostic (Decorated (GatMember mode) × List TokenTree) := do
  let (vis, head) ← parseVisibilityPrefix ts
  match gatHead head with
  | none =>
    let (old, rest) ← parseAssociatedMemberPrefix (gatAssociatedMode mode) eof attrs ts
    return (⟨old.decoration, .ordinary old.value⟩, rest)
  | some (kw, tail) =>
    if vis.isSome then throw (expectedGat eof ts "GAT without visibility")
    let (name, afterName) ← parseIdentPrefix eof tail
    let (params?, afterParams) ← parseGenericParamsPrefix eof afterName
    let params ← requireGat eof afterName "generic parameters" params?
    let (ending, rest) ← parseGatTail eof mode afterParams
    return (⟨⟨attrs, none⟩, .gat ⟨kw, name, params, ending⟩⟩, rest)

public def parseGatBodyPrefix (mode : GatMode) (eof : Nat) (ts : List TokenTree) :
    Except Diagnostic (GatBody mode × List TokenTree) := do
  let .group .brace op cl children :: rest := ts | throw (expectedGat eof ts "trait or impl body")
  let (attrs, members) ← ItemSequence.parseAssociated cl.startByte children
    (parseGatMemberPrefix mode cl.startByte)
  return (⟨op, cl, attrs, members⟩, rest)

public def parseGatItemPrefix (eof : Nat) (ts : List TokenTree) :
    Except Diagnostic (Decorated GatItem × List TokenTree) := do
  let (dec, input) ← parseItemDecorationPrefix eof ts
  match input with
  | .leaf kw (.word "trait") :: tail =>
    let (head, afterHead) ← parseTraitHeadPrefix eof tail
    let (body, rest) ← parseGatBodyPrefix .declaration eof afterHead
    return (⟨dec, .traitItem kw ⟨head.name, head.generics, head.whereClause⟩ body⟩, rest)
  | .leaf kw (.word "impl") :: tail =>
    let (head, afterHead) ← parseImplHeadPrefix eof tail
    let traitRef ← requireGat eof input "positive trait impl" head.traitRef
    let (body, rest) ← parseGatBodyPrefix .assignment eof afterHead
    return (⟨dec, .implItem kw ⟨head.generics, traitRef, head.selfTy, head.whereClause⟩ body⟩, rest)
  | _ => throw (expectedGat eof input "trait or positive trait impl")

public def parseGatTrees (eof : Nat) (ts : List TokenTree) : Except Diagnostic (Decorated GatItem) := do
  let (item, rest) ← parseGatItemPrefix eof ts
  if !rest.isEmpty then throw (expectedGat eof rest "end of input")
  return item

public def parseGatItem (source : String) : Except Diagnostic (Decorated GatItem) := do
  let g ← group (← lex source)
  parseGatTrees g.eofByte g.trees

/-- Independent production: shared prefix delegates, then the exact mode-specific
punctuation, RHS and `where` order, with the original sibling suffix. -/
public def GatTailPrefix (eof : Nat) (input : List TokenTree) :
    {mode : GatMode} → GatTail mode → List TokenTree → Prop
  | _, .required bounds clause semi, rest =>
    ∃ afterBounds afterWhere,
      (match bounds with
       | none => gatColon input = false ∧ afterBounds = input
       | some b => gatColon input = true ∧ parseTypeBoundsPrefix eof gatBoundsEnd input = .ok (b, afterBounds)) ∧
      parseWhereClausePrefix eof afterBounds = .ok (clause, afterWhere) ∧
      gatSemi afterWhere = some (semi, rest)
  | _, .assigned eq rhs clause semi, rest =>
    ∃ afterEq afterTy afterWhere, gatEquals input = some (eq, afterEq) ∧
      parseTyPrefix eof afterEq = .ok (rhs, afterTy) ∧
      parseWhereClausePrefix eof afterTy = .ok (clause, afterWhere) ∧
      gatSemi afterWhere = some (semi, rest)

public def GatMemberPrefix (mode : GatMode) (eof : Nat) (attrs : List Attribute) (input : List TokenTree)
    (value : Decorated (GatMember mode)) (rest : List TokenTree) : Prop :=
  match value.value with
  | .ordinary old =>
    (∃ vis head, parseVisibilityPrefix input = .ok (vis, head) ∧ gatHead head = none) ∧
    CheckedAssociatedMember (gatAssociatedMode mode) eof attrs input ⟨value.decoration, old⟩ rest
  | .gat item =>
    value.decoration = ⟨attrs, none⟩ ∧
    ∃ head tail afterName afterParams, parseVisibilityPrefix input = .ok (none, head) ∧
      gatHead head = some (item.keyword, tail) ∧ parseIdentPrefix eof tail = .ok (item.name, afterName) ∧
      parseGenericParamsPrefix eof afterName = .ok (some item.params, afterParams) ∧
      GatTailPrefix eof afterParams item.tail rest

public inductive GatBodyPrefix (mode : GatMode) : List TokenTree → GatBody mode → List TokenTree → Prop where
  | brace {op cl : Span} {children rest : List TokenTree} {attrs members}
      (entries : AssociatedEntriesOf (fun ts r => parseAttributePrefix cl.startByte ts = .ok r)
        (GatMemberPrefix mode cl.startByte) (children.length + 1) true [] children attrs members) :
      GatBodyPrefix mode (.group .brace op cl children :: rest) ⟨op, cl, attrs, members⟩ rest

end Silmaril.Languages.Rust.Grammar
