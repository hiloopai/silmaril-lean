module
public import Silmaril.Formats.Lemon.Table.Runtime.Push.Defs
public import Silmaril.Formats.Sqlite.Sql.Transactions.Lemon.Defs

/-! The existing bounded engine with the transaction reduction algebra.
A finite frontier certificate relates concrete stacks to syntax phases. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Sql.Transactions.Lemon

open Silmaril.Formats.Lemon.Table (Key RuleId)
open Silmaril.Formats.Lemon.Table.Runtime (PushControl PushQueries terminalInput)
open Silmaril.Formats.Lemon.Runtime (Entry Event Halt Hooks Input Report runFeed)

def Token.major : Token → String
  | .begin => "BEGIN"
  | .deferred => "DEFERRED"
  | .immediate => "IMMEDIATE"
  | .exclusive => "EXCLUSIVE"
  | .transaction => "TRANSACTION"
  | .commit => "COMMIT"
  | .endTransaction => "END"
  | .rollback => "ROLLBACK"
  | .identifier => "ID"
  | .string => "STRING"
  | .semi => "SEMI"

def feedInput : Option Token → Input Key Unit
  | none => .eof ()
  | some token => terminalInput token.major ()

abbrev Stack := List (Entry PushControl Key TransactionValue)
abbrev FeedReport := Report Stack Unit Key RuleId TransactionStatement

def transactionHooks (table : PushQueries) :
    Hooks Unit Unit PushControl Key RuleId Unit TransactionValue Unit TransactionStatement where
  reduce _ _ id stack _ _ :=
    let value := match table.production id with
      | none => .other
      | some production => transactionReduction production (stack.map (·.minor))
    (value, (), match value with | .statement statement => [statement] | _ => [])
  accept _ _ _ := ((), [])
  syntaxError _ _ _ _ := ((), [])
  discardInput _ _ _ _ := ((), [])
  overflow _ _ _ := ((), [])
  discard _ _ _ _ := ((), [])

/-- The fixed capacity includes the sentinel. The fuel budget is per token or EOF. -/
def capacity : Nat := 50

def fuelBound : Nat := 8

def feed (table : PushQueries) (fuel : Nat) (stack : Stack) (token : Option Token) : FeedReport :=
  runFeed (table.machine (fun _ => .other)) (transactionHooks table)
    capacity () () (feedInput token) fuel stack ()

def observations (report : FeedReport) : List TransactionStatement :=
  report.events.filterMap fun
    | .effect statement => some statement
    | _ => none

/-- Follow successive shifts from an input stack, stop at the first other
token outcome, and push EOF after the last token. Only EOF acceptance exposes
the accumulated ASTs. -/
def runFrom (table : PushQueries) (fuel : Nat) (stack : Stack) :
    List Token → Except Halt (List TransactionStatement)
  | [] =>
    let report := feed table fuel stack none
    if report.halt = .accepted then .ok (observations report) else .error report.halt
  | token :: tail =>
    let report := feed table fuel stack (some token)
    if report.halt = .shifted then
      (runFrom table fuel report.state tail).map (observations report ++ ·)
    else .error report.halt

def run (table : PushQueries) (fuel : Nat) (tokens : List Token) :
    Except Halt (List TransactionStatement) :=
  runFrom table fuel [] tokens

def syntaxResult : Option (List TransactionStatement) → Except Halt (List TransactionStatement)
  | none => .error .rejected
  | some statements => .ok statements

namespace Certificate

structure Node where
  phase : Phase
  stack : Stack
  deriving DecidableEq, Repr

def initial : Node := ⟨.initial, []⟩

/-- Check one EOF or token push. Compare observations on shifts and acceptance.
Continue a shift at an exact stack and syntax phase present in the frontier. -/
def checkStep (table : PushQueries) (frontier : List Node) (node : Node)
    (input : Option Token) : Bool :=
  let report := feed table fuelBound node.stack input
  match input with
  | none => match finish node.phase with
    | none => decide (report.halt = .rejected)
    | some out => decide (report.halt = .accepted ∧ observations report = out)
  | some token => match advance node.phase token with
    | none => decide (report.halt = .rejected)
    | some (next, out) =>
      decide (report.halt = .shifted ∧ observations report = out ∧
        (⟨next, report.state⟩ : Node) ∈ frontier)

def checkNode (table : PushQueries) (frontier : List Node) (node : Node) : Bool :=
  decide (node.stack.length + 1 ≤ capacity) &&
    (none :: Token.alphabet.map some).all (checkStep table frontier node)

/-- A finite certificate for the unbounded list language. Check the initial
stack, the capacity precondition, EOF, and every token from every node. -/
def check (table : PushQueries) (frontier : List Node) : Bool :=
  decide (initial ∈ frontier) && frontier.all (checkNode table frontier)

/-- Compare full single-push reports at the finite frontier. This validation
uses only the two push implementations, including on inputs they reject. -/
def sameFeeds (reference candidate : PushQueries) (frontier : List Node) : Bool :=
  frontier.all fun node =>
    (none :: Token.alphabet.map some).all fun input =>
      decide (feed reference fuelBound node.stack input = feed candidate fuelBound node.stack input)

end Certificate
end Silmaril.Formats.Sqlite.Sql.Transactions.Lemon
