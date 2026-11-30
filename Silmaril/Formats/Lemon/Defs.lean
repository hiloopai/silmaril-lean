module

/-! Source syntax for Lemon grammars. Names retain their spelling. The AST
keeps grammar order and C payloads, with whitespace and comments outside
payloads treated as trivia. It can represent input before a configuration
has selected the active grammar. -/
@[expose] public section
namespace Silmaril.Formats.Lemon

abbrev Configuration := List String

inductive Condition where
  | macro (name : String)
  | not (test : Condition)
  | and (left right : Condition)
  | or (left right : Condition)
  deriving Repr, BEq

def Condition.eval (defines : Configuration) : Condition → Bool
  | .macro name => defines.contains name
  | .not test => !test.eval defines
  | .and left right => left.eval defines && right.eval defines
  | .or left right => left.eval defines || right.eval defines

inductive Guard where
  | ifExpr (test : Condition)
  | ifdef (name : String)
  | ifndef (name : String)
  deriving Repr, BEq

def Guard.eval (defines : Configuration) : Guard → Bool
  | .ifExpr test => test.eval defines
  | .ifdef name => defines.contains name
  | .ifndef name => !defines.contains name

/-- The suffixes on the %else and %endif lines are Lemon-ignored text. The
optional pair distinguishes an absent %else from a present, empty arm. -/
inductive Guarded (α : Type) where
  | item (value : α)
  | branch (guard : Guard) (yes : List (Guarded α))
      (no : Option (String × List (Guarded α))) (endNote : String)
  deriving Repr, BEq

mutual
  def Guarded.select {α : Type} (defines : Configuration) : Guarded α → List α
    | .item value => [value]
    | .branch guard yes no _ =>
      if guard.eval defines then Guarded.selectAll defines yes
      else match no with
        | some (_, items) => Guarded.selectAll defines items
        | none => []
  termination_by node => sizeOf node

  def Guarded.selectAll {α : Type} (defines : Configuration) : List (Guarded α) → List α
    | [] => []
    | node :: rest => node.select defines ++ Guarded.selectAll defines rest
  termination_by items => sizeOf items
end

inductive Separator where
  | pipe
  | slash
  deriving Repr, BEq

structure Binding where
  name : String
  alias : Option String := none
  deriving Repr, BEq

/-- A compound occupies one RHS position with one alias, even when multiple
terminal names can fill that position. A bare name can refer to a token class. -/
structure Slot where
  head : String
  alternatives : List (Separator × String) := []
  alias : Option String := none
  deriving Repr, BEq

inductive Action where
  | code (body : String)
  | neverReduce
  deriving Repr, BEq

structure Rule where
  lhs : Binding
  rhs : List Slot
  override : Option String := none
  action : Option Action := none
  deriving Repr, BEq

inductive Associativity where
  | left
  | right
  | nonassoc
  deriving Repr, BEq

/-- A single Lemon declaration argument. Quoted and braced text is its
verbatim interior, with no C parsing or escape decoding. -/
inductive Argument where
  | bare (text : String)
  | quoted (text : String)
  | braced (text : String)
  deriving Repr, BEq

inductive Setting where
  | name | tokenPrefix | tokenType | defaultType | extraArgument | extraContext
  | stackSize | stackSizeLimit | realloc | free
  deriving Repr, BEq

inductive Hook where
  | include | code | syntaxError | stackOverflow | parseAccept | parseFailure
  | tokenDestructor | defaultDestructor
  deriving Repr, BEq

/-- %token_class permits both plain members and members prefixed by a
compound separator. The separator belongs to the source spelling only. -/
structure ClassMember where
  token : String
  separator : Option Separator := none
  deriving Repr, BEq

inductive Directive where
  | token (members : List (Guarded String))
  | tokenClass (name : String) (members : List (Guarded ClassMember))
  | fallback (target : String) (members : List (Guarded String))
  | wildcard (token : String)
  | precedence (assoc : Associativity) (members : List (Guarded String))
  | startSymbol (name : String)
  | type (symbol : String) (arg : Argument)
  | destructor (symbol : String) (arg : Argument)
  | setting (kind : Setting) (arg : Argument)
  | hook (kind : Hook) (arg : Argument)
  deriving Repr, BEq

inductive Item where
  | rule (rule : Rule)
  | directive (directive : Directive)
  deriving Repr, BEq

structure Source where
  items : List (Guarded Item)
  deriving Repr, BEq

/-- Select top-level items in order. Token-list directives retain their own
guarded members, which consumers select using the same configuration. -/
def Source.activeItems (source : Source) (defines : Configuration) : List Item :=
  Guarded.selectAll defines source.items

end Silmaril.Formats.Lemon
