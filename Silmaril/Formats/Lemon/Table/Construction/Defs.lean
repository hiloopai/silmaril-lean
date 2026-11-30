module
public import Silmaril.Formats.Lemon.Table.Source.Defs
import Std.Data.HashMap
import Std.Data.HashSet

namespace Silmaril.Formats.Lemon.Table

private structure Index where
  rules : Std.HashMap RuleId Production := {}
  byLhs : Std.HashMap String (Array Item) := {}
  itemCount : Nat := 0

private def index (grammar : Grammar) : Index := Id.run do
  let mut out : Index := {}
  for rule in grammar.rules do
    out := { out with
      rules := out.rules.insert rule.id rule
      byLhs := out.byLhs.alter rule.lhs (fun items => some ((items.getD #[]).push ⟨rule.id, 0⟩))
      itemCount := out.itemCount + rule.rhs.size + 1 }
  return out

private structure First where
  nullable : Bool := false
  tokens : Std.HashSet String := {}
  deriving Inhabited

private def firstAfter (table : Std.HashMap String First) (rhs : Array Slot)
    (offset : Nat) : First := Id.run do
  let mut tokens : Std.HashSet String := {}
  for i in [offset:rhs.size] do
    match rhs[i]! with
    | .nonterminal name =>
      let first := table.getD name {}
      tokens := tokens.insertMany first.tokens.toList
      unless first.nullable do return ⟨false, tokens⟩
    | slot => return ⟨false, tokens.insertMany slot.terminals⟩
  return ⟨true, tokens⟩

private def firstSets (grammar : Grammar) (idx : Index) : Except String (Std.HashMap String First) := do
  let mut table : Std.HashMap String First := {}
  -- Every changing pass adds at least one nullable or FIRST fact.
  for _ in [:idx.byLhs.size * (grammar.terminals.length + 1) + 1] do
    let mut changed := false
    for rule in grammar.rules do
      let first := firstAfter table rule.rhs 0
      let old := table.getD rule.lhs {}
      let new : First := ⟨old.nullable || first.nullable, old.tokens.insertMany first.tokens.toList⟩
      if old.nullable != new.nullable || old.tokens.size != new.tokens.size then
        table := table.insert rule.lhs new
        changed := true
    unless changed do return table
  throw "FIRST saturation exceeded its fact bound"

private def itemOrder (a b : Item) : Bool :=
  if a.rule == b.rule then a.dot ≤ b.dot else a.rule.occurrence < b.rule.occurrence

private def nextSlot (idx : Index) (item : Item) : Option Slot :=
  idx.rules[item.rule]!.rhs[item.dot]?

private def closure (idx : Index) (kernel : List Item) : List Item := Id.run do
  let mut items := kernel.toArray
  let mut seen : Std.HashSet Item := ({} : Std.HashSet Item).insertMany kernel
  for i in [:idx.itemCount] do
    if i == items.size then break
    if let some (.nonterminal name) := nextSlot idx items[i]! then
      for item in idx.byLhs.getD name #[] do
        unless seen.contains item do
          seen := seen.insert item
          items := items.push item
  return items.toList.mergeSort itemOrder

private def successors (idx : Index) (items : List Item) : List (Slot × List Item) := Id.run do
  let mut slots : Array Slot := #[]
  let mut groups : Std.HashMap Slot (List Item) := {}
  for item in items do
    if let some slot := nextSlot idx item then
      unless groups.contains slot do slots := slots.push slot
      let advanced := { item with dot := item.dot + 1 }
      groups := groups.alter slot (fun prev => some (advanced :: prev.getD []))
  return slots.toList.map fun slot => (slot, (groups.getD slot []).reverse)

private def lr0 (grammar : Grammar) (idx : Index) : Except String (Array State) := do
  let initial := (idx.byLhs.getD grammar.start #[]).toList
  let mut kernels : Std.HashMap (List Item) Nat := ({} : Std.HashMap _ _).insert initial 0
  let mut states : Array State := #[{ kernel := initial }]
  -- Kernels are subsets of the finite set of dotted source productions.
  for stateId in [:2 ^ idx.itemCount + 1] do
    if stateId == states.size then return states
    let state := states[stateId]!
    let items := closure idx state.kernel
    let mut transitions := #[]
    for (slot, kernel) in successors idx items do
      let target := kernels.getD kernel states.size
      if target == states.size then
        kernels := kernels.insert kernel target
        states := states.push { kernel }
      transitions := transitions.push (slot, target)
    states := states.set! stateId { state with
      items := items.toArray.map (·, []), transitions }
  throw "LR(0) construction exceeded its kernel bound"

private structure Propagation where
  edges : Array (Array Nat)
  sets : Array (Std.HashSet Lookahead)
  queue : Array (Nat × Lookahead) := #[]

private def Propagation.add (g : Propagation) (node : Nat) (token : Lookahead) : Propagation :=
  if g.sets[node]!.contains token then g
  else { g with
    sets := g.sets.modify node (·.insert token)
    queue := g.queue.push (node, token) }

private def lookaheads (grammar : Grammar) (idx : Index) (first : Std.HashMap String First)
    (states : Array State) :
    Array State := Id.run do
  let mut nodes : Std.HashMap (Nat × Item) Nat := {}
  for h : sid in [:states.size] do
    for (item, _) in states[sid].items do
      nodes := nodes.insert (sid, item) nodes.size
  let count := nodes.size
  let mut graph : Propagation := ⟨Array.replicate count #[], Array.replicate count {}, #[]⟩
  for item in states[0]!.kernel do
    graph := graph.add nodes[(0, item)]! .eof
  for h : sid in [:states.size] do
    let state := states[sid]
    let targets := ({} : Std.HashMap Slot Nat).insertMany state.transitions
    for (item, _) in state.items do
      let node := nodes[(sid, item)]!
      if let some slot := nextSlot idx item then
        let advanced := { item with dot := item.dot + 1 }
        let target := nodes[(targets[slot]!, advanced)]!
        graph := { graph with edges := graph.edges.modify node (·.push target) }
        if let .nonterminal name := slot then
          let suffix := firstAfter first idx.rules[item.rule]!.rhs (item.dot + 1)
          for child in idx.byLhs.getD name #[] do
            let childNode := nodes[(sid, child)]!
            for token in suffix.tokens.toList do
              graph := graph.add childNode (.token token)
            if suffix.nullable then
              graph := { graph with edges := graph.edges.modify node (·.push childNode) }
  -- Each (node, lookahead) enters the queue once, including the EOF facts.
  for i in [:count * (grammar.terminals.length + 1)] do
    if i == graph.queue.size then break
    let (node, token) := graph.queue[i]!
    for target in graph.edges[node]! do
      graph := graph.add target token
  return (List.range states.size).toArray.map fun sid =>
    let state := states[sid]!
    { state with items := state.items.map fun (item, _) =>
      let tokens := graph.sets[nodes[(sid, item)]!]!.toList
      (item, tokens.mergeSort fun a b =>
        match a, b with
        | .eof, _ => true
        | .token _, .eof => false
        | .token a, .token b => a ≤ b) }

private def priority (grammar : Grammar) (idx : Index) (rule : RuleId) : Option Priority :=
  idx.rules[rule]!.precedenceToken.bind (fun name => grammar.priorities.lookup name)

/-- Return the survivors in their original positions and the number of
unresolved comparisons. In the nonassoc case the pin rewrites the shift
in place and leaves the reduce entry available for later comparisons. -/
private def resolve (grammar : Grammar) (idx : Index) (key : Key) (a b : Action) :
    Option Action × Option Action × Nat :=
  match key, a, b with
  | .terminal (.token name), .shift _, .reduce rule =>
    match grammar.priorities.lookup name, priority grammar idx rule with
    | some tok, some prod =>
      if tok.level > prod.level then (some a, none, 0)
      else if tok.level < prod.level then (none, some b, 0)
      else match tok.associativity with
        | .left => (none, some b, 0)
        | .right => (some a, none, 0)
        | .nonassoc => (some .error, some b, 0)
    | _, _ => (some a, none, 1)
  | _, .shift _, .reduce _ => (some a, none, 1)
  | _, .reduce r, .reduce s =>
    match priority grammar idx r, priority grammar idx s with
    | some p, some q =>
      if p.level > q.level then (some a, none, 0)
      else if p.level < q.level then (none, some b, 0)
      else (some a, none, 1)
    | _, _ => (some a, none, 1)
  | _, _, _ => (some a, some b, 0)

private def resolveCell (grammar : Grammar) (idx : Index) (key : Key)
    (candidates : Array Action) : Array Action × Nat := Id.run do
  let mut actions := candidates.map some
  let mut conflicts := 0
  for i in [:actions.size] do
    for j in [i + 1:actions.size] do
      if let (some a, some b) := (actions[i]!, actions[j]!) then
        let (first, second, count) := resolve grammar idx key a b
        actions := (actions.set! i first).set! j second
        conflicts := conflicts + count
  return (actions.filterMap id, conflicts)

private def shiftKeys : Slot → List Key
  | .nonterminal name => [.nonterminal name]
  | slot => slot.terminals.map (.terminal ∘ .token)

private def addReductions (idx : Index) (state : State) (cells : Std.HashMap Key (Array Action)) :
    Std.HashMap Key (Array Action) := Id.run do
  let mut cells := cells
  for (item, tokens) in state.items do
    if (nextSlot idx item).isNone then
      for tok in tokens do
        cells := cells.alter (.terminal tok) fun prev => some ((prev.getD #[]).push (.reduce item.rule))
  return cells

private def actions (grammar : Grammar) (idx : Index) (states : Array State) :
    Except String Automaton := do
  let mut out := #[]
  let mut conflicts := 0
  for h : sid in [:states.size] do
    let state := states[sid]
    let mut cells : Std.HashMap Key (Array Action) := {}
    for (slot, target) in state.transitions do
      for key in shiftKeys slot do
        if cells.contains key then
          throw s!"overlapping shifts at state {sid} on {repr key}"
        cells := cells.insert key #[.shift target]
    if sid == 0 then cells := cells.insert (.nonterminal grammar.start) #[.accept]
    let mut row := #[]
    for (key, candidates) in (addReductions idx state cells).toList do
      let (resolved, count) := resolveCell grammar idx key candidates
      row := resolved.foldl (fun row action => row.push (key, action)) row
      conflicts := conflicts + count
    out := out.push { state with actions := row }
  return ⟨grammar, out, conflicts⟩

/-- Reconstruct Lemon's uncompressed logical table from activated source
occurrences and metadata. The LR(0) graph is keyed
by kernels. FIRST-of-suffix seeds and nullable closure and shift edges
saturate the lookaheads of all items on that graph. -/
public def constructFromGrammar (grammar : Grammar) : Except String Automaton := do
  let idx := index grammar
  let first ← firstSets grammar idx
  let states ← lr0 grammar idx
  actions grammar idx (lookaheads grammar idx first states)

/-- Elaborate one source configuration and reconstruct its logical table. -/
public def construct (source : Lemon.Source) (defines : Configuration) : Except String Automaton :=
  elaborate source defines >>= constructFromGrammar

end Silmaril.Formats.Lemon.Table
