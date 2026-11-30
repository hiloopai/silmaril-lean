module
public import Silmaril.Formats.Sqlite.Sql.Transactions.Lemon.Correspondence.Defs

/-! The transaction footprint of the normalized Lean tables for SQLite
1e4e45df2465b56feeccc75f413be502768f95a9. Both configured profiles give
the same footprint in logical state and source occurrence numbering.
The source regression compares this data with both reconstructed tables. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Sql.Transactions.Lemon.Pinned

open Silmaril.Formats.Lemon.Table (Key Production Slot)
open Silmaril.Formats.Lemon.Table.Runtime (Decision PushQueries PushTable Row terminalLookup)
open Silmaril.Formats.Sqlite.Sql.Transactions.Lemon (Stack Token TransactionMode TransactionStatement)
open Silmaril.Formats.Sqlite.Sql.Transactions.Lemon.Certificate (Node)

def terminal (name : String) : Key := .terminal (.token name)

def columns : List Key :=
  .terminal .eof :: Token.alphabet.map (terminal ∘ Token.major) ++ [terminal "ANY"] ++
    ["input", "cmdlist", "ecmd", "cmdx", "cmd", "trans_opt", "transtype", "nm", "with"].map
      Key.nonterminal

def productions : List Production :=
  [rule 0 "input" [n "cmdlist"],
   rule 1 "cmdlist" [n "cmdlist", n "ecmd"],
   rule 3 "ecmd" [t "SEMI"],
   rule 4 "ecmd" [n "cmdx", t "SEMI"],
   rule 8 "cmdx" [n "cmd"] true,
   rule 9 "cmd" [t "BEGIN", n "transtype", n "trans_opt"] true,
   rule 10 "trans_opt" [],
   rule 11 "trans_opt" [t "TRANSACTION"],
   rule 12 "trans_opt" [t "TRANSACTION", n "nm"],
   rule 13 "transtype" [] true,
   rule 14 "transtype" [t "DEFERRED"] true,
   rule 15 "transtype" [t "IMMEDIATE"] true,
   rule 16 "transtype" [t "EXCLUSIVE"] true,
   rule 17 "cmd" [.multiTerminal ["COMMIT", "END"], n "trans_opt"] true,
   rule 18 "cmd" [t "ROLLBACK", n "trans_opt"] true,
   rule 41 "nm" [.multiTerminal ["ID", "INDEXED", "JOIN_KW"]],
   rule 42 "nm" [t "STRING"],
   rule 374 "with" []]
where
  t := Slot.terminal
  n := Slot.nonterminal
  rule (id : Nat) (lhs : String) (rhs : List Slot) (hasCode : Bool := false) : Production :=
    ⟨⟨id⟩, lhs, rhs.toArray, none, hasCode⟩

def rows : List (Nat × Decision × List (Key × Decision)) :=
  [(0, reduce 374, starts ++ commandGotos ++
    [(n "ecmd", .shift 1), (n "cmdlist", .shift 1), (n "input", .accept)]),
   (1, reduce 374, starts ++ commandGotos ++
    [(n "ecmd", reduce 1), (.terminal .eof, reduce 0)]),
   (4, .error, [(t "SEMI", shiftReduce 4)]),
   (8, reduce 13, [(t "DEFERRED", shiftReduce 14), (t "IMMEDIATE", shiftReduce 15),
    (t "EXCLUSIVE", shiftReduce 16), (n "transtype", .shift 39)]),
   (9, reduce 10, suffix (reduce 17)),
   (10, reduce 10, suffix (.shift 45)),
   (25, .error, []),
   (39, reduce 10, suffix (reduce 9)),
   (43, reduce 11, [(t "ID", shiftReduce 41), (t "STRING", shiftReduce 42), (n "nm", reduce 12)]),
   (45, reduce 18, [])]
where
  t := terminal
  n := Key.nonterminal
  reduce (id : Nat) := Decision.reduce ⟨id⟩
  shiftReduce (id : Nat) := Decision.shiftReduce ⟨id⟩
  starts := [(t "BEGIN", .shift 8), (t "COMMIT", .shift 9), (t "END", .shift 9),
    (t "ROLLBACK", .shift 10), (t "SEMI", shiftReduce 3)]
  commandGotos := [(n "cmdx", .shift 4), (n "cmd", reduce 8), (n "with", .shift 25)]
  suffix (goto : Decision) := [(t "TRANSACTION", .shift 43), (n "trans_opt", goto)]

def fallback : List (String × String) :=
  ["BEGIN", "DEFERRED", "END", "EXCLUSIVE", "IMMEDIATE", "ROLLBACK"].map (·, "ID")

def row (state : Nat) : Option (Decision × List (Key × Decision)) :=
  rows.lookup state

def direct (state : Nat) (key : Key) : Option Decision :=
  (row state).bind fun (_, cells) => cells.lookup key

def wildcard : Option String := some "ANY"

/-- The source-derived table restricted to the checked footprint. Both table
representations pass through the same terminal lookup and push adapter. -/
def table : PushQueries where
  known input := columns.contains (.terminal input)
  terminal := terminalLookup (fun input => columns.contains (.terminal input))
    (fun state => (row state).map Prod.fst) (fun state input => direct state (.terminal input))
    fallback wildcard
  production id := productions.find? (·.id == id)
  gotoAction state name := direct state (.nonterminal name)
  retained state := (row state).isSome

/-- Compare the pinned data with a full source-derived table. Every footprint
cell is checked, including direct misses. The report comparison
also runs against that table in the SQLite parser regression. -/
def agreesWith (source : PushTable) : Bool :=
  columns.all source.tables.codes.contains &&
  source.tables.wildcard == wildcard &&
  Token.alphabet.all (fun token =>
    source.tables.fallback.lookup token.major == fallback.lookup token.major) &&
  productions.all (fun rule => source.productions[rule.id]? == some rule) &&
  rows.all (fun (state, otherwise, _) =>
    (source.tables.rows[state]?.join.map Row.default) == some otherwise &&
    columns.all (fun key => source.tables.direct state key == direct state key))

def prefixCell (lhs : String) : Stack :=
  [⟨.lookup (.state 1), .nonterminal lhs, .other⟩]

/-- The concrete frontier after a returning shift above a given prefix.
Fallback leaves the original terminal major. -/
def afterPrefix (tail : Stack) : List Node :=
  let begin := shift 8 .begin tail
  [⟨.between, pending 3 .semi tail⟩,
   ⟨.between, pending 4 .semi (nonterminal 4 "cmdx" :: tail)⟩,
   ⟨.beginMode, begin⟩] ++
  (modes.map fun (token, id, mode) => ⟨.suffix (.begin mode), pending id token begin⟩) ++
  ((endings tail).flatMap fun (statement, stack) =>
    ⟨.suffix statement, stack⟩ :: withSuffix statement stack) ++
  (modes.flatMap fun (_, _, mode) =>
    withSuffix (.begin mode) (nonterminal 39 "transtype" (.mode mode) :: begin))
where
  shift (id : Nat) (token : Token) (tail : Stack) : Stack :=
    ⟨.lookup (.state id), terminal token.major, .other⟩ :: tail
  pending (id : Nat) (token : Token) (tail : Stack) : Stack :=
    ⟨.lookup (.pending ⟨id⟩), terminal token.major, .other⟩ :: tail
  nonterminal (id : Nat) (name : String) (value : TransactionValue := .other) :=
    (⟨.lookup (.state id), .nonterminal name, value⟩ :
      Silmaril.Formats.Lemon.Runtime.Entry _ _ _)
  modes : List (Token × Nat × TransactionMode) :=
    [(.deferred, 14, .deferred), (.immediate, 15, .immediate), (.exclusive, 16, .exclusive)]
  endings (tail : Stack) : List (TransactionStatement × Stack) :=
    [(.commit, shift 9 .commit tail), (.commit, shift 9 .endTransaction tail),
      (.rollback, shift 10 .rollback tail)]
  withSuffix (statement : TransactionStatement) (stack : Stack) : List Node :=
    let transaction := shift 43 .transaction stack
    ⟨.transactionName statement, transaction⟩ ::
      ((Token.alphabet.filter Token.isName).map fun token =>
        ⟨.named, pending (if token = .string then 42 else 41) token transaction⟩)

/-- Unary goto compression can leave an `ecmd` major at the same control as
`cmdlist`. The frontier distinguishes these cells and the empty prefix. -/
def frontier : List Node :=
  Certificate.initial ::
    (afterPrefix [] ++ afterPrefix (prefixCell "ecmd") ++ afterPrefix (prefixCell "cmdlist"))

end Silmaril.Formats.Sqlite.Sql.Transactions.Lemon.Pinned
