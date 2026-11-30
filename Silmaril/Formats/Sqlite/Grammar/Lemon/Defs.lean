module
public import Silmaril.Formats.Lemon.Defs

/-! Name-based comparison of configured Lemon source and the broad SQLite
CFG tables. This projection expands a multi-terminal slot into ordinary
CFG choices. It does not apply a Lemon state machine's action lookup. -/
namespace Silmaril.Formats.Sqlite.Grammar.Lemon

open Silmaril.Formats.Lemon

@[expose] public section
def defaultConfiguration : Configuration := []
def extendedConfiguration : Configuration :=
  ["SQLITE_ENABLE_UPDATE_DELETE_LIMIT", "SQLITE_ENABLE_ORDERED_SET_AGGREGATES"]

/-- A symbol in a projected SQLite production. -/
inductive Symbol where
  | terminal (name : String)
  | nonterminal (name : String)
  deriving DecidableEq, Repr

structure Production where
  lhs : String
  rhs : List (Symbol)
  override : Option String
  deriving DecidableEq, Repr

structure Tables where
  start : String
  occurrences : Nat
  productions : Array Production
  fallback : Array (String × Array String)
  wildcard : Option String
  precedence : Array (String × Nat × Associativity)
  deriving Repr

structure Projection where
  tables : Tables
  terminals : List String
  nonterminals : List String
  deriving Repr
end

private structure Accumulator where
  classes : List (String × List String) := []
  start : Option String := none
  firstLhs : Option String := none
  occurrences : Nat := 0
  productions : Array Production := #[]
  fallback : Array (String × Array String) := #[]
  wildcard : Option String := none
  precedence : Array (String × Nat × Associativity) := #[]
  level : Nat := 0
  terminals : List String := []
  nonterminals : List String := []

private def isTerminal (name : String) : Bool :=
  name.toList.head?.any (fun c => 'A' ≤ c && c ≤ 'Z')

private def choices (classes : List (String × List String)) (slot : Slot) :
    Except String (List (Symbol)) :=
  let suffix := slot.alternatives.map Prod.snd
  match classes.lookup slot.head with
  | some members =>
    if suffix.isEmpty then .ok (members.map .terminal)
    else .error s!"explicit alternatives on declared token class {slot.head}"
  | none =>
    if isTerminal slot.head then .ok ((slot.head :: suffix).map .terminal)
    else if suffix.isEmpty then .ok [.nonterminal slot.head]
    else .error s!"compound starts with nonterminal {slot.head}"

private def projectItem (defines : Configuration) (acc : Accumulator) :
    Item → Except String Accumulator
  | .rule rule => do
    let slots ← rule.rhs.mapM (choices acc.classes)
    let expansions := slots.foldr (fun opts suffixes =>
      opts.flatMap (fun sym => suffixes.map (sym :: ·))) [[]]
    let symbols := slots.flatten
    let terminals := symbols.filterMap fun
      | .terminal token => some token
      | .nonterminal _ => none
    let nonterminals := symbols.filterMap fun
      | .terminal _ => none
      | .nonterminal name => some name
    return { acc with
      firstLhs := acc.firstLhs.or (some rule.lhs.name)
      occurrences := acc.occurrences + 1
      productions := expansions.foldl
        (fun out rhs => out.push ⟨rule.lhs.name, rhs, rule.override⟩) acc.productions
      terminals := rule.override.toList ++ terminals ++ acc.terminals
      nonterminals := rule.lhs.name :: nonterminals ++ acc.nonterminals }
  | .directive directive =>
    match directive with
    | .token items =>
      .ok { acc with terminals := Guarded.selectAll defines items ++ acc.terminals }
    | .tokenClass name items => do
      let tokens := (Guarded.selectAll defines items).map ClassMember.token
      if (acc.classes.lookup name).isSome || tokens.isEmpty then
        .error s!"duplicate or empty token class {name}"
      else
        return { acc with classes := (name, tokens) :: acc.classes
                          terminals := tokens ++ acc.terminals }
    | .fallback target items =>
      let tokens := Guarded.selectAll defines items
      .ok { acc with fallback := acc.fallback.push (target, tokens.toArray)
                     terminals := target :: tokens ++ acc.terminals }
    | .wildcard token =>
      if acc.wildcard.isSome then .error "multiple wildcard declarations"
      else .ok { acc with wildcard := some token, terminals := token :: acc.terminals }
    | .precedence assoc items =>
      let tokens := Guarded.selectAll defines items
      let level := acc.level + 1
      .ok { acc with level
                     precedence := tokens.foldl
                       (fun out token => out.push (token, level, assoc)) acc.precedence
                     terminals := tokens ++ acc.terminals }
    | .startSymbol name =>
      if acc.start.isSome then .error "multiple start symbols"
      else .ok { acc with start := some name }
    | .type name _ | .destructor name _ =>
      if isTerminal name then .ok { acc with terminals := name :: acc.terminals }
      else if (acc.classes.lookup name).isSome then .ok acc
      else .ok { acc with nonterminals := name :: acc.nonterminals }
    | .setting .. | .hook .. => .ok acc

/-- Expand each active source occurrence in place in left-to-right Cartesian
order. Declared token classes are resolved at their point of use. Terminal
and nonterminal inventories include declared symbols and may have repetitions. -/
public def project (source : Source) (defines : Configuration) : Except String Projection := do
  let acc ← (source.activeItems defines).foldlM (projectItem defines) {}
  let some start := acc.start.or acc.firstLhs | .error "Lemon grammar has no start rule"
  return ⟨⟨start, acc.occurrences, acc.productions, acc.fallback,
    acc.wildcard, acc.precedence⟩, acc.terminals, acc.nonterminals⟩

end Silmaril.Formats.Sqlite.Grammar.Lemon
