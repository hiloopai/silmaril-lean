module
public import Init

/-! A token language for SQLite transaction scripts. The recognizer uses the
syntax of the slice and the allowed spellings of a transaction name. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Sql.Transactions.Lemon

inductive TransactionMode where
  | deferred
  | immediate
  | exclusive
  deriving DecidableEq, Repr

/-- The AST produced for an unnamed transaction. -/
inductive TransactionStatement where
  | begin (mode : TransactionMode)
  | commit
  | rollback
  deriving DecidableEq, Repr

/-- Token kinds in the slice, with identifier and string payloads erased.
The feed supplies EOF separately, exactly once at the end of the list. -/
inductive Token where
  | begin | deferred | immediate | exclusive | transaction
  | commit | endTransaction | rollback | identifier | string | semi
  deriving DecidableEq, Repr

def Token.alphabet : List Token :=
  [.begin, .deferred, .immediate, .exclusive, .transaction, .commit,
    .endTransaction, .rollback, .identifier, .string, .semi]

/-- Name spellings in this alphabet. The keyword cases are SQLite's
fallback-to-identifier spellings in the name position. -/
def Token.isName : Token → Bool
  | .begin | .deferred | .immediate | .exclusive | .endTransaction | .rollback
  | .identifier | .string => true
  | _ => false

inductive Phase where
  | initial
  | between
  | beginMode
  | suffix (statement : TransactionStatement)
  | transactionName (statement : TransactionStatement)
  | named
  deriving DecidableEq, Repr

/-- Decide the next syntax phase. A semicolon ends each command, and a bare
semicolon counts as an empty command. Only unnamed transactions emit an AST. -/
def advance : Phase → Token → Option (Phase × List TransactionStatement)
  | .initial | .between => startCommand
  | .beginMode => fun
    | .deferred => some (.suffix (.begin .deferred), [])
    | .immediate => some (.suffix (.begin .immediate), [])
    | .exclusive => some (.suffix (.begin .exclusive), [])
    | .transaction => some (.transactionName (.begin .deferred), [])
    | .semi => some (.between, [.begin .deferred])
    | _ => none
  | .suffix statement => fun
    | .transaction => some (.transactionName statement, [])
    | .semi => some (.between, [statement])
    | _ => none
  | .transactionName statement => fun
    | .semi => some (.between, [statement])
    | token => if token.isName then some (.named, []) else none
  | .named => fun
    | .semi => some (.between, [])
    | _ => none
where
  startCommand : Token → Option (Phase × List TransactionStatement)
    | .semi => some (.between, [])
    | .begin => some (.beginMode, [])
    | .commit | .endTransaction => some (.suffix .commit, [])
    | .rollback => some (.suffix .rollback, [])
    | _ => none

/-- At least one command, including an empty command, must have ended. -/
def finish : Phase → Option (List TransactionStatement)
  | .between => some []
  | _ => none

def recognizeFrom (phase : Phase) : List Token → Option (List TransactionStatement)
  | [] => finish phase
  | token :: tail => do
    let (next, here) ← advance phase token
    let rest ← recognizeFrom next tail
    return here ++ rest

/-- Defined ASTs in source order for a syntactically accepted script.
A named transaction or empty command contributes no AST. -/
def recognize (tokens : List Token) : Option (List TransactionStatement) :=
  recognizeFrom .initial tokens

end Silmaril.Formats.Sqlite.Sql.Transactions.Lemon
