module
import Silmaril.Formats.Lemon.Semantics.Execution.Thms
public meta import Silmaril.Formats.Lemon.Semantics.Execution.Agreement.Defs
public meta import Silmaril.Formats.Lemon.Semantics.Execution.Defs
public meta import Silmaril.Formats.Lemon.Runtime.Execution.Defs

/-! A small committed table tests the grammar certificate and raw syntax observations. -/
namespace Silmaril.Formats.Lemon.Semantics

open Table (Grammar Key Production)
open Table.Runtime (PushControl PushTable Tables)

private def initial : PushControl := .lookup (.state 0)
private def afterFirst : PushControl := .lookup (.state 1)
private def pendingPair : PushControl := .lookup (.pending ⟨2⟩)
private def pendingItem : PushControl := .lookup (.pending ⟨1⟩)
private def afterItem : PushControl := .lookup (.state 2)

private def start : Production := ⟨⟨0⟩, "start", #[.nonterminal "item"], none, false⟩
private def item : Production := ⟨⟨1⟩, "item", #[.nonterminal "pair"], none, true⟩
private def pair : Production :=
  ⟨⟨2⟩, "pair", #[.multiTerminal ["A", "ANY"], .multiTerminal ["A", "ANY"]], none, false⟩

private def grammar : Grammar :=
  ⟨"start", #[start, item, pair], ["A", "ANY", "KW", "OTHER", "ERR"], [],
    [("KW", "A"), ("ERR", "A")], some "ANY"⟩

private def policy : Policy PushControl where
  grammar := grammar
  initial := initial
  rows := [
    (initial, ⟨[(.token "A", .shift afterFirst), (.token "ANY", .shift afterFirst),
                (.token "ERR", .error)], .error,
      [("start", .accept), ("item", afterItem), ("pair", pendingItem)]⟩),
    (afterFirst, ⟨[(.token "A", .shift pendingPair), (.token "ANY", .shift pendingPair)], .error, []⟩),
    (pendingPair, ⟨[], .reduce pair.id, []⟩),
    (pendingItem, ⟨[], .reduce item.id, []⟩),
    (afterItem, ⟨[(.eof, .reduce start.id)], .error, []⟩),
    (.accept, ⟨[], .accept, []⟩)]
  edges := [(initial, .terminal (.token "A"), afterFirst),
    (initial, .terminal (.token "ANY"), afterFirst),
    (afterFirst, .terminal (.token "A"), pendingPair),
    (afterFirst, .terminal (.token "ANY"), pendingPair),
    (initial, .nonterminal "start", .accept), (initial, .nonterminal "item", afterItem),
    (initial, .nonterminal "pair", pendingItem)]

private def table : PushTable :=
  let keys : List Key := [.terminal .eof, .terminal (.token "A"), .terminal (.token "ANY"),
    .terminal (.token "KW"), .terminal (.token "OTHER"), .terminal (.token "ERR"),
    .nonterminal "start", .nonterminal "item", .nonterminal "pair"]
  let tables : Tables := {
    retained := #[0, 1, 2]
    rows := #[some ⟨#[none, some (.shift 1), some (.shift 1), none, none, some .error,
                     some .accept, some (.shift 2), some (.reduce item.id)], .error⟩,
      some ⟨#[none, some (.shiftReduce pair.id), some (.shiftReduce pair.id)], .error⟩,
      some ⟨#[some (.reduce start.id)], .error⟩]
    autoReduce := #[]
    rules := #[start.id, item.id, pair.id]
    codes := ({} : Std.HashMap Key Nat).insertMany (keys.zipIdx)
    fallback := grammar.fallback
    wildcard := grammar.wildcard }
  tables.forPush grammar

example : policy.check = true := by decide

example : { policy with grammar := { grammar with rules := #[start, item,
    { pair with rhs := #[.terminal "A", .terminal "A"] }] } }.check = false := by decide

example : policy.select initial (.token "ERR") = (some (.token "ERR"), .error) := by decide
example : policy.select initial (.token "KW") = (some (.token "A"), .shift afterFirst) := by decide
example : policy.select afterFirst (.token "OTHER") = (some (.token "ANY"), .shift pendingPair) := by decide
example : policy.select initial .eof = (none, .error) := by decide

private def firstToken : Token Nat := ⟨"KW", 11⟩
private def secondToken : Token Nat := ⟨"OTHER", 22⟩
private def pairTree := Tree.node pair.id "pair" [.leaf firstToken, .leaf secondToken]
private def itemTree := Tree.node item.id "item" [pairTree]
private def startTree := Tree.node start.id "start" [itemTree]

private def expected : Trace Nat :=
  [.shift (.terminal (.token "KW")), .shift (.terminal (.token "OTHER")),
   .reduce pair.id, .effect (.eof 33, pairTree), .reduce item.id, .effect (.eof 33, itemTree),
   .reduce start.id, .effect (.eof 33, startTree), .accept]

#eval show IO Unit from do
  let tokens := [firstToken, secondToken]
  let report := run table 3 4 33 tokens []
  unless report.halt == .accepted && report.state.isEmpty && reprStr report.events == reprStr expected do
    throw (IO.userError s!"unexpected grammar fixture trace {repr report}")
  unless (run table 3 3 33 tokens []).halt == .exhausted do
    throw (IO.userError "the EOF reduction chain requires four decisions")
  unless (run table 2 4 33 tokens []).halt == .overflow do
    throw (IO.userError "the two leaves require room above the sentinel")

private def outer : Production := ⟨⟨3⟩, "outer", #[.nonterminal "item"], none, false⟩
private def foldedStart : Production := { start with rhs := #[.nonterminal "outer"] }
private def foldedItem : Production := { item with hasCode := false }
private def foldedPolicy : Policy PushControl where
  grammar := { grammar with rules := #[foldedStart, foldedItem, pair, outer] }
  initial := initial
  rows := [
    (initial, ⟨[(.token "A", .shift afterFirst), (.token "ANY", .shift afterFirst),
                (.token "ERR", .error)], .error,
      [("start", .accept), ("outer", afterItem), ("item", afterItem), ("pair", afterItem)]⟩),
    (afterFirst, ⟨[(.token "A", .shift pendingPair), (.token "ANY", .shift pendingPair)], .error, []⟩),
    (pendingPair, ⟨[], .reduce pair.id, []⟩),
    (pendingItem, ⟨[], .reduce item.id, []⟩),
    (.lookup (.pending outer.id), ⟨[], .reduce outer.id, []⟩),
    (.lookup (.pending foldedStart.id), ⟨[], .reduce foldedStart.id, []⟩),
    (afterItem, ⟨[(.eof, .reduce start.id)], .error, []⟩),
    (.accept, ⟨[], .accept, []⟩)]
  edges := [(initial, .terminal (.token "A"), afterFirst),
    (initial, .terminal (.token "ANY"), afterFirst),
    (afterFirst, .terminal (.token "A"), pendingPair),
    (afterFirst, .terminal (.token "ANY"), pendingPair),
    (initial, .nonterminal "start", .accept), (initial, .nonterminal "outer", afterItem)]
  folds := [((initial, "pair"), [⟨item.id, "item"⟩, ⟨outer.id, "outer"⟩]),
    ((initial, "item"), [⟨outer.id, "outer"⟩])]

example : foldedPolicy.check = true := by decide

example : { foldedPolicy with folds := [] }.check = false := by decide

example : { foldedPolicy with grammar := { foldedPolicy.grammar with
    rules := #[foldedStart, item, pair, outer] } }.check = false := by decide

example : { foldedPolicy with grammar := { foldedPolicy.grammar with
    rules := #[foldedStart, { foldedItem with rhs := #[.nonterminal "different"] }, pair, outer] } }.check
      = false := by decide

private def foldedTable : PushTable :=
  let tables := table.tables
  let first := tables.rows[0]!.get!
  let direct := (first.direct.set! 8 (some (.shift 2))).push (some (.shift 2))
  { tables with
    rows := tables.rows.set! 0 (some { first with direct })
    codes := tables.codes.insert (.nonterminal "outer") 9 }.forPush foldedPolicy.grammar

private def reconstructed : Tree Nat :=
  .node start.id "start" [.folded ⟨outer.id, "outer"⟩ (.folded ⟨item.id, "item"⟩ pairTree)]

private def foldedTrace : Trace Nat :=
  [.shift (.terminal (.token "KW")), .shift (.terminal (.token "OTHER")),
   .reduce pair.id, .effect (.eof 33, pairTree),
   .reduce start.id, .effect (.eof 33, reconstructed.eraseFolds), .accept]

#eval show IO Unit from do
  unless Agreement.check foldedTable foldedPolicy && !Agreement.check foldedTable policy do
    throw (IO.userError "runtime agreement did not distinguish the folded table")
  let report := run foldedTable 3 3 33 [firstToken, secondToken] []
  unless report.halt == .accepted && reprStr report.events == reprStr foldedTrace do
    throw (IO.userError s!"unexpected folded grammar trace {repr report}")

end Silmaril.Formats.Lemon.Semantics
