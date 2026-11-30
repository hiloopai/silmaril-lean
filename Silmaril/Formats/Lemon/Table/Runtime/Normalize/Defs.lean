module
public import Silmaril.Formats.Lemon.Table.Runtime.Defs
public import Silmaril.Formats.Lemon.Table.Fold.Defs

namespace Silmaril.Formats.Lemon.Table.Runtime

/-- A nonempty fold chain at a retained state's original goto symbol. -/
public structure GotoFold where
  state : Nat
  rhs : String
  steps : List FoldStep
  deriving Repr

private def isTerminal : Key → Bool
  | .terminal _ => true
  | .nonterminal _ => false

private structure Compressed where
  cells : Array (Key × Action)
  defaultRule : Option RuleId
  autoReduce : Option RuleId
  deriving Inhabited

private def compress (grammar : Grammar) (rules : Std.HashMap RuleId Production)
    (ordered : Array (Key × Action)) : Except String Compressed := do
  let mut frequency : Std.HashMap RuleId Nat := {}
  for (_, action) in ordered do
    if let .reduce id := action then
      let some rule := rules[id]? | throw s!"unknown reduction rule {repr id}"
      if rule.lhs != grammar.start then
        frequency := frequency.alter id (fun count => some (count.getD 0 + 1))
  let mut best := none
  let mut bestCount := 0
  unless ordered.any (fun (key, action) =>
      match key, action with
      | .terminal (.token name), .shift _ => grammar.wildcard == some name
      | _, _ => false) do
    -- Strict improvement keeps the first reduction on a frequency tie.
    for (_, action) in ordered do
      if let .reduce id := action then
        let count := frequency.getD id 0
        if count > bestCount then
          best := some id
          bestCount := count
  let cells := ordered.filter (fun (_, action) =>
    match action with
    | .reduce id => best != some id
    | _ => true)
  let blocked := cells.any (fun (_, action) =>
    match action with
    | .shift _ | .reduce _ => true
    | _ => false)
  return ⟨cells, best, if blocked then none else best⟩

private def substitute (rows : Array Compressed) (action : Action) : Except String Decision := do
  match action with
  | .shift target =>
    let some row := rows[target]? | throw s!"unknown shift state {target}"
    return (row.autoReduce.map .shiftReduce).getD (.shift target)
  | .reduce rule => return .reduce rule
  | .accept => return .accept
  | .error => return .error

private def simplifyGoto (rules : Std.HashMap RuleId Production)
    (cells : Array (Key × Decision)) (key : Key) (initial : Decision) :
    Except String (Decision × List FoldStep) := do
  let .nonterminal rhs := key | return (initial, [])
  let mut action := initial
  let mut rhs := rhs
  let mut steps : List FoldStep := []
  for _ in [:cells.size + 1] do
    let .shiftReduce id := action | return (action, steps.reverse)
    let some rule := rules[id]? | throw s!"unknown shift-reduce rule {repr id}"
    if rule.hasCode || rule.rhs.size != 1 then return (.reduce id, steps.reverse)
    unless rule.id == id && rule.rhs == #[.nonterminal rhs] do
      throw s!"unit-rule goto RHS mismatch at {rhs} for {repr id}"
    -- Use the original row throughout, even if the LHS is itself folded.
    let lhs := Key.nonterminal rule.lhs
    let some (_, next) := cells.find? (fun entry => entry.1 == lhs && entry.1 != .nonterminal rhs)
      | throw s!"missing unit-rule goto for {rule.lhs}"
    action := next
    rhs := rule.lhs
    steps := ⟨id, rule.lhs⟩ :: steps
  throw s!"cyclic unit-rule goto at {repr key}"

private structure Ranked where
  id : Nat
  oldIndex : Nat
  gotos : Nat
  terminals : Nat

private def Ranked.before (left right : Ranked) : Bool :=
  if left.gotos != right.gotos then left.gotos > right.gotos
  else if left.terminals != right.terminals then left.terminals > right.terminals
  else left.oldIndex > right.oldIndex

/-- Normalize FindActions rows for the pinned generator's no-error-symbol
profile. Kernel identities and symbol scan order are inputs. Defaults,
substitutions, resorting and elision are computed from the logical rows.
The second result records the source rule occurrences folded out of live gotos. -/
public def normalizeWithFolds (table : Automaton) (numbering : Numbering) :
    Except String (Tables × Array GotoFold) := do
  let states := table.states.size
  let symbols := numbering.symbols
  unless states > 0 && numbering.states[0]? == some 0 &&
      numbering.states.toList.mergeSort == List.range states do
    throw "expected a permutation of logical states starting at state zero"
  let codes := ({} : Std.HashMap Key Nat).insertMany
    (symbols.toList.zipIdx.map (fun (key, code) => (key, code)))
  let terminals := (.terminal .eof : Key) :: table.grammar.terminals.map (.terminal ∘ .token)
  unless codes.size == symbols.size && symbols[0]? == some (.terminal .eof) &&
      (symbols.toList.take terminals.length).all isTerminal do
    throw "invalid Lemon symbol numbering"
  unless terminals.all codes.contains &&
      (symbols.filter isTerminal).size == terminals.length do
    throw "Lemon numbering does not cover the terminal alphabet"
  let productions := table.grammar.rules
  let rules := ({} : Std.HashMap RuleId Production).insertMany
    (productions.map (fun rule => (rule.id, rule)))
  let mut compressed := #[]
  for state in table.states do
    unless state.actions.all (fun entry => codes.contains entry.1) do
      throw "Lemon numbering does not cover a logical action key"
    let ordered := state.actions.toList.mergeSort
      (fun left right => codes.getD left.1 0 ≤ codes.getD right.1 0)
    compressed := compressed.push (← compress table.grammar rules ordered.toArray)
  let mut rows : Array Row := #[]
  let mut folds : Array GotoFold := #[]
  let mut counts : Array (Nat × Nat) := #[]
  for state in compressed do
    let cells ← state.cells.mapM fun (key, action) => do
      return (key, ← substitute compressed action)
    let mut direct := Array.replicate symbols.size none
    let mut terminalCount := 0
    for (key, initial) in cells do
      let (action, steps) ← simplifyGoto rules cells key initial
      if let .nonterminal rhs := key then
        unless steps.isEmpty do
          folds := folds.push ⟨rows.size, rhs, steps⟩
      let code := codes.getD key 0
      -- acttab_insert writes the entries sequentially, so a later surviving
      -- entry at the same key overwrites the earlier one.
      direct := direct.set! code (some action)
      if isTerminal key then terminalCount := terminalCount + 1
    counts := counts.push (cells.size - terminalCount, terminalCount)
    rows := rows.push ⟨direct, (state.defaultRule.map .reduce).getD .error⟩
  let ranking := numbering.states.toList.zipIdx.map fun (id, oldIndex) =>
    let (gotos, terminalCount) := counts[id]!
    (⟨id, oldIndex, gotos, terminalCount⟩ : Ranked)
  let sorted := #[0] ++ ((ranking.drop 1).mergeSort Ranked.before).toArray.map (·.id)
  let mut retained := sorted
  for _ in [:states - 1] do
    let some id := retained.back? | throw "missing retained state"
    if compressed[id]!.autoReduce.isNone then break
    retained := retained.pop
  let live := ({} : Std.HashMap Nat Unit).insertMany (retained.map (·, ()))
  for id in retained do
    for action in rows[id]!.direct do
      if let some (.shift target) := action then
        unless live.contains target do throw s!"shift to elided state {target}"
  let runtimeRules := (productions.filter (·.hasCode)) ++ (productions.filter (!·.hasCode))
  let retainedRows := rows.mapIdx (fun id row => if live.contains id then some row else none)
  return (⟨retained, retainedRows, compressed.map (·.autoReduce), runtimeRules.map (·.id),
    codes, table.grammar.fallback, table.grammar.wildcard⟩, folds.filter (live.contains ·.state))

/-- The ordinary runtime table, with folded occurrence metadata projected out. -/
public def normalize (table : Automaton) (numbering : Numbering) : Except String Tables :=
  (normalizeWithFolds table numbering).map Prod.fst

end Silmaril.Formats.Lemon.Table.Runtime
