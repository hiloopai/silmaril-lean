module
public import Silmaril.Formats.Lemon.Table.Defs

namespace Silmaril.Formats.Lemon.Table

private abbrev Selected := Nat × Array (RuleId × Lemon.Item)

mutual
  private def select (defines : Configuration) (active : Bool) (acc : Selected) :
      Guarded Lemon.Item → Selected
    | .item item =>
      (acc.1 + (match item with | .rule _ => 1 | _ => 0),
        if active then acc.2.push (⟨acc.1⟩, item) else acc.2)
    | .branch guard yes no _ =>
      let test := guard.eval defines
      let acc := selectAll defines (active && test) acc yes
      match no with
      | some (_, items) => selectAll defines (active && !test) acc items
      | none => acc
  termination_by node => sizeOf node

  private def selectAll (defines : Configuration) (active : Bool) (acc : Selected) :
      List (Guarded Lemon.Item) → Selected
    | [] => acc
    | item :: rest => selectAll defines active (select defines active acc item) rest
  termination_by items => sizeOf items
end

private structure Elaboration where
  rules : Array Production := #[]
  classes : List (String × List String) := []
  terminals : List String := []
  seenNonterminals : List String := []
  priorities : List (String × Priority) := []
  level : Nat := 0
  fallback : List (String × String) := []
  wildcard : Option String := none
  start : Option String := none

private def isTerminal (name : String) : Bool :=
  name.toList.head?.any (fun c => 'A' ≤ c && c ≤ 'Z')

private def isNonterminal (name : String) : Bool :=
  name.toList.head?.any (fun c => 'a' ≤ c && c ≤ 'z')

private def checkTerminals (names : List String) : Except String Unit := do
  unless names.all isTerminal do
    throw s!"expected terminal names: {names}"

private def slot (classes : List (String × List String)) (value : Lemon.Slot) :
    Except String Slot := do
  let suffix := value.alternatives.map Prod.snd
  if let some members := classes.lookup value.head then
    unless suffix.isEmpty do throw s!"explicit alternatives on token class {value.head}"
    return .multiTerminal members
  if suffix.isEmpty then
    return if isTerminal value.head then .terminal value.head else .nonterminal value.head
  let members := value.head :: suffix
  checkTerminals members
  return .multiTerminal members

private def directive (defines : Configuration) (acc : Elaboration) :
    Directive → Except String Elaboration
  | .token members => do
    let names := Guarded.selectAll defines members
    checkTerminals names
    return { acc with terminals := acc.terminals ++ names }
  | .tokenClass name members => do
    let names := (Guarded.selectAll defines members).map ClassMember.token
    checkTerminals names
    if !isNonterminal name || names.isEmpty || (acc.classes.lookup name).isSome ||
        acc.seenNonterminals.contains name then
      throw s!"invalid token class {name}"
    return { acc with classes := (name, names) :: acc.classes, terminals := acc.terminals ++ names }
  | .fallback target members => do
    let names := Guarded.selectAll defines members
    checkTerminals (target :: names)
    return { acc with
      fallback := acc.fallback ++ names.map (·, target)
      terminals := target :: names ++ acc.terminals }
  | .wildcard name => do
    checkTerminals [name]
    if acc.wildcard.isSome then throw "multiple wildcard declarations"
    return { acc with wildcard := some name, terminals := name :: acc.terminals }
  | .precedence assoc members => do
    let names := Guarded.selectAll defines members
    checkTerminals names
    let level := acc.level + 1
    return { acc with
      level
      priorities := acc.priorities ++ names.map (·, ⟨level, assoc⟩)
      terminals := acc.terminals ++ names }
  | .startSymbol name => do
    if acc.start.isSome then throw "multiple start symbol declarations"
    return { acc with start := some name }
  | .type name _ | .destructor name _ =>
    if isTerminal name then return { acc with terminals := name :: acc.terminals }
    else return { acc with seenNonterminals := name :: acc.seenNonterminals }
  | .setting .. | .hook .. => return acc

private def validMappings {α : Type} (mappings : List (String × α)) : Bool :=
  let keys := mappings.map Prod.fst
  keys.eraseDups.length == keys.length

private def collectItem (defines : Configuration) (acc : Elaboration) :
    RuleId × Lemon.Item → Except String Elaboration
  | (_, .directive value) => directive defines acc value
  | (id, .rule rule) => do
    if !isNonterminal rule.lhs.name || (acc.classes.lookup rule.lhs.name).isSome then
      throw s!"invalid rule LHS {rule.lhs.name}"
    checkTerminals rule.override.toList
    let rhs ← rule.rhs.mapM (slot acc.classes)
    let nonterminals := rhs.filterMap fun
      | .nonterminal name => some name
      | _ => none
    let hasCode := match rule.action with
      | some (.code _) => true
      | _ => false
    return { acc with
      rules := acc.rules.push ⟨id, rule.lhs.name, rhs.toArray, rule.override, hasCode⟩
      terminals := rule.override.toList ++ rhs.flatMap Slot.terminals ++ acc.terminals
      seenNonterminals := rule.lhs.name :: nonterminals ++ acc.seenNonterminals }

private abbrev Collection := Nat × Elaboration

private def collectNode (defines : Configuration) (state : Collection)
    (node : Guarded Lemon.Item) : Except String Collection := do
  let (next, items) := select defines true (state.1, #[]) node
  return (next, ← items.toList.foldlM (collectItem defines) state.2)

private def collect (defines : Configuration) (state : Collection)
    (nodes : List (Guarded Lemon.Item)) : Except String Collection :=
  nodes.foldlM (collectNode defines) state

private def prepare (acc : Elaboration) : Except String (String × List String) := do
  unless validMappings acc.priorities do throw "duplicate precedence declaration for a terminal"
  unless validMappings acc.fallback do throw "duplicate fallback for a terminal"
  if acc.fallback.any (fun (_, target) => (acc.fallback.lookup target).isSome) then
    throw "chained fallback"
  let some start := acc.start.or (acc.rules[0]?.map (·.lhs))
    | throw "grammar has no start rule"
  let lhs := acc.rules.toList.map (·.lhs) |>.eraseDups
  unless lhs.contains start do throw s!"start symbol {start} has no rules"
  return (start, lhs)

private def finishRule (start : String) (lhs : List String) (priorities : List (String × Priority))
    (rule : Production) : Except String Production := do
  if rule.lhs == "error" then throw "Lemon error recovery is outside the table profile"
  for item in rule.rhs do
    if let .nonterminal name := item then
      if name == "error" then throw "Lemon error recovery is outside the table profile"
      if name == start then throw s!"start symbol {start} occurs on a RHS"
      unless lhs.contains name do throw s!"nonterminal {name} has no rules"
  let inferred := (rule.rhs.toList.flatMap Slot.terminals).find? fun name =>
    (priorities.lookup name).isSome
  return { rule with precedenceToken := rule.precedenceToken.or inferred }

private def finish (acc : Elaboration) : Except String Grammar := do
  let (start, lhs) ← prepare acc
  let rules ← acc.rules.toList.mapM (finishRule start lhs acc.priorities)
  return ⟨start, rules.toArray, acc.terminals.eraseDups.mergeSort, acc.priorities, acc.fallback,
    acc.wildcard⟩

/-- Elaborate the SQLite Lemon source profile into ordered, unexpanded
productions. A token class resolves at its point of use. Lemon's start
symbol may have several productions and cannot appear on any RHS. This
profile excludes the recovery symbol and chained fallbacks. -/
public def elaborate (source : Lemon.Source) (defines : Configuration) : Except String Grammar := do
  let (_, acc) ← collect defines (0, {}) source.items
  finish acc

end Silmaril.Formats.Lemon.Table
