module
public import Silmaril.Formats.Lemon.Defs

/-! Logical tables at Lemon's FindActions boundary, before encoding or compression. -/
@[expose] public section
namespace Silmaril.Formats.Lemon.Table

/-- Zero-based rule occurrence in the source tree, visiting both guard arms in order. -/
structure RuleId where
  occurrence : Nat
  deriving Repr, Inhabited, DecidableEq, BEq, ReflBEq, LawfulBEq, Hashable

inductive Lookahead where
  | eof
  | token (name : String)
  deriving Repr, Inhabited, DecidableEq, BEq, ReflBEq, LawfulBEq, Hashable

inductive Slot where
  | terminal (name : String)
  | nonterminal (name : String)
  | multiTerminal (members : List String)
  deriving Repr, Inhabited, DecidableEq, BEq, Hashable

def Slot.terminals : Slot → List String
  | .terminal name => [name]
  | .multiTerminal members => members
  | .nonterminal _ => []

structure Priority where
  level : Nat
  associativity : Associativity
  deriving Repr, BEq

structure Production where
  id : RuleId
  lhs : String
  rhs : Array Slot
  /-- The explicit marker, or the first RHS symbol with declared precedence. -/
  precedenceToken : Option String
  /-- An explicit C action at the point where Lemon compresses its tables. -/
  hasCode : Bool := false
  deriving Repr, Inhabited, DecidableEq, BEq

structure Grammar where
  start : String
  rules : Array Production
  /-- The terminal alphabet, excluding the distinguished EOF. -/
  terminals : List String
  priorities : List (String × Priority)
  fallback : List (String × String)
  wildcard : Option String
  deriving Repr

structure Item where
  rule : RuleId
  dot : Nat
  deriving Repr, Inhabited, DecidableEq, BEq, Hashable

inductive Key where
  | terminal (lookahead : Lookahead)
  | nonterminal (name : String)
  deriving Repr, Inhabited, DecidableEq, BEq, ReflBEq, LawfulBEq, Hashable

inductive Action where
  | shift (state : Nat)
  | reduce (rule : RuleId)
  | accept
  | error
  deriving Repr, Inhabited, DecidableEq, BEq

structure State where
  kernel : List Item
  /-- Every item in the LR(0) closure and its least propagated lookahead set. -/
  items : Array (Item × List Lookahead) := #[]
  /-- One target kernel per distinct whole slot after a dot. -/
  transitions : Array (Slot × Nat) := #[]
  /-- The surviving entries of FindActions, in per-key order. A nonassoc
  comparison can leave both an explicit error and a reduction for one key. -/
  actions : Array (Key × Action) := #[]
  deriving Repr, Inhabited

structure Automaton where
  grammar : Grammar
  states : Array State
  unresolvedConflicts : Nat
  deriving Repr

/-- Terminal lookup on a runtime row supplied by the caller. Its direct
entries and default may come from a compressed table. A direct explicit
error counts as a hit. After a direct miss, one fallback is tried, then a
wildcard for a non-EOF token, then the state's default. -/
def effectiveLookup {α : Type} (direct : Lookahead → Option α) (fallback : List (String × String))
    (wildcard : Option String) (default : α) (input : Lookahead) : α :=
  match direct input with
  | some action => action
  | none =>
    match input with
    | .eof => default
    | .token name =>
      match (fallback.lookup name).bind (direct ∘ .token) with
      | some action => action
      | none => (wildcard.bind (direct ∘ .token)).getD default

end Silmaril.Formats.Lemon.Table
