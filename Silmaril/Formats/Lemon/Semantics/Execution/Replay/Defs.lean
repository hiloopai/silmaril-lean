module
public import Silmaril.Formats.Lemon.Semantics.Execution.Defs

namespace Silmaril.Formats.Lemon.Semantics.Replay

open Table (FoldStep Grammar Key Lookahead RuleId)
open Table.Runtime (PushControl PushQueries terminalLookup)

@[expose] public section

/-- Stable indices for the entire push-control type, including controls outside a profile. -/
def controlIndex : PushControl → Nat
  | .accept => 0
  | .invalid => 1
  | .lookup (.state id) => 2 * id + 2
  | .lookup (.pending rule) => 2 * rule.occurrence + 3

def controlOfIndex (index : Nat) : PushControl :=
  if index = 0 then .accept
  else if index = 1 then .invalid
  else if index % 2 = 0 then .lookup (.state (index / 2 - 1))
  else .lookup (.pending ⟨index / 2 - 1⟩)

/-- Split dense indices into short arrays for reduction in the kernel. -/
abbrev Blocks (α : Type) := Array (Array α)

def Blocks.get? {α : Type} (blocks : Blocks α) (index : Nat) : Option α :=
  blocks[index / 32]?.bind (fun block => block[index % 32]?)

def Blocks.endIndex {α : Type} (blocks : Blocks α) : Nat :=
  32 * (blocks.size - 1) + ((blocks.back?).map Array.size).getD 0

/-- Direct terminal and goto commitments after default selection and unary folding. -/
structure StateRow where
  direct : List (Lookahead × Table.Runtime.Decision)
  default : Table.Runtime.Decision
  gotos : List (String × Table.Runtime.Decision)
  deriving Inhabited

/-- The normalized boundary. Reverse edges retain the selected terminal
or the last LHS of a folded goto. Grammar metadata is supplied separately. -/
structure Input where
  limit : Nat
  states : Blocks (Option StateRow)
  incoming : Blocks (List (PushControl × Key))
  folds : List ((PushControl × String) × List FoldStep)

def production (grammar : Grammar) (id : RuleId) : Option Table.Production :=
  grammar.rules.find? (fun rule => rule.id == id)

def terminalAction : Table.Runtime.Decision → Action PushControl
  | .shift state => .shift (.lookup (.state state))
  | .shiftReduce rule => .shift (.lookup (.pending rule))
  | .reduce rule => .reduce rule
  | .accept => .accept
  | .error => .error

def gotoTarget : Table.Runtime.Decision → Option PushControl
  | .shift state => some (.lookup (.state state))
  | .reduce rule => some (.lookup (.pending rule))
  | .accept => some .accept
  | _ => none

def StateRow.policy (row : StateRow) : Row PushControl :=
  ⟨row.direct.map (fun (look, act) => (look, terminalAction act)), terminalAction row.default,
    row.gotos.filterMap (fun cell => (gotoTarget cell.2).map (cell.1, ·))⟩

def Input.state (input : Input) (id : Nat) : Option StateRow :=
  if controlIndex (.lookup (.state id)) < input.limit then (input.states.get? id).join else none

def Input.row (input : Input) (grammar : Grammar) (q : PushControl) : Option (Row PushControl) :=
  if controlIndex q < input.limit then
    match q with
    | .lookup (.state id) => (input.state id).map StateRow.policy
    | .lookup (.pending id) => (production grammar id).map (fun _ => ⟨[], .reduce id, []⟩)
    | .accept => some ⟨[], .accept, []⟩
    | .invalid => none
  else none

def Input.predecessors (input : Input) (q : PushControl) : List (PushControl × Key) :=
  if controlIndex q < input.limit then (input.incoming.get? (controlIndex q)).getD [] else []

def Input.rows (input : Input) (grammar : Grammar) : List (PushControl × Row PushControl) :=
  (List.range input.limit).filterMap fun i =>
    let q := controlOfIndex i
    (input.row grammar q).map (q, ·)

def Input.edges (input : Input) : List (PushControl × Key × PushControl) :=
  (List.range input.limit).flatMap fun i =>
    let q := controlOfIndex i
    (input.predecessors q).map (fun (source, key) => (source, key, q))

def Input.policy (input : Input) (grammar : Grammar) : Policy PushControl where
  grammar := grammar
  initial := .lookup (.state 0)
  rows := input.rows grammar
  edges := input.edges
  folds := input.folds

def Input.goto (input : Input) (grammar : Grammar) (q : PushControl) (lhs : String) :
    Option PushControl :=
  (input.row grammar q).bind (fun row => row.gotos.lookup lhs)

def Input.checkWindow (input : Input) (grammar : Grammar) (lhs : String) :
    List Table.Slot → PushControl → Bool
  | [], q => (input.goto grammar q lhs).isSome
  | slot :: slots, q => decide (q ≠ .lookup (.state 0)) &&
      (input.predecessors q).all (fun (source, key) =>
        decide (matchesSlot slot key) && input.checkWindow grammar lhs slots source)

def Input.hasEdge (input : Input) (source : PushControl) (key : Key) (target : PushControl) : Bool :=
  (input.predecessors target).any (fun entry => decide (entry = (source, key)))

def Input.checkCell (input : Input) (grammar : Grammar) (q : PushControl) :
    Option Lookahead × Action PushControl → Bool
  | (some (.token name), .shift target) => input.hasEdge q (.terminal (.token name)) target
  | (_, .shift _) => false
  | (_, .reduce id) =>
    if decide (q = .lookup (.state 0)) || !(input.predecessors q).isEmpty then
      match production grammar id with
      | none => false
      | some prod => input.checkWindow grammar prod.lhs prod.rhs.toList.reverse q
    else true
  | _ => true

def Input.select (input : Input) (grammar : Grammar) (q : PushControl) (look : Lookahead) :
    Option Lookahead × Action PushControl :=
  selectRow grammar (input.row grammar q) look

def Input.fold (input : Input) (q : PushControl) (lhs : String) : List FoldStep :=
  letI : BEq PushControl := instBEqOfDecidableEq
  (input.folds.lookup (q, lhs)).getD []

def Input.checkRow (input : Input) (grammar : Grammar) (q : PushControl) : Bool :=
  match input.row grammar q with
  | none => true
  | some row =>
    (input.checkCell grammar q (none, row.default) &&
      row.direct.all (fun (look, act) => input.checkCell grammar q (some look, act))) &&
    row.gotos.all fun (lhs, target) =>
      let steps := input.fold q lhs
      Table.checkFoldChain (production grammar) lhs steps &&
        input.hasEdge q (.nonterminal (Table.foldLhs lhs steps)) target

def Input.checkRoots (input : Input) (grammar : Grammar) (q : PushControl) : Bool :=
  if (input.select grammar q .eof).2 = .accept then
    (input.predecessors q).all fun (source, key) =>
      if source = .lookup (.state 0) then decide (key = .nonterminal grammar.start) else true
  else true

/-- The finite normalized queries consumed by the push interpreter. -/
def Input.queries (input : Input) (grammar : Grammar) : PushQueries where
  known := knownInput grammar
  terminal := terminalLookup (knownInput grammar) (fun id => (input.state id).map StateRow.default)
    (fun id look => (input.state id).bind (fun row => row.direct.lookup look))
    grammar.fallback grammar.wildcard
  production := production grammar
  gotoAction id lhs := (input.state id).bind (fun row => row.gotos.lookup lhs)
  retained id := (input.state id).isSome

def Input.checkDomain (input : Input) (grammar : Grammar) : Bool :=
  (decide (0 < input.limit ∧ 2 * input.states.endIndex ≤ input.limit ∧
      input.incoming.endIndex ≤ input.limit) &&
    input.states.toList.all (fun block => decide (block.size ≤ 32)) &&
    input.incoming.toList.all (fun block => decide (block.size ≤ 32))) &&
  grammar.rules.toList.all (fun prod => decide (controlIndex (.lookup (.pending prod.id)) < input.limit))

def checkShift (valid : PushControl → Bool) : Table.Runtime.Decision → Bool
  | .shift target => valid (.lookup (.state target))
  | .shiftReduce rule => valid (.lookup (.pending rule))
  | _ => true

def StateRow.checkTargets (row : StateRow) (valid : PushControl → Bool) : Bool :=
  checkShift valid row.default && row.direct.all (checkShift valid ∘ Prod.snd) &&
    row.gotos.all (fun (_, action) => ((gotoTarget action).map valid).getD false)

def Input.checkTargets (input : Input) (grammar : Grammar) (q : PushControl) : Bool :=
  match q with
  | .lookup (.state id) =>
    match input.state id with
    | none => true
    | some row => row.checkTargets (input.queries grammar).validTarget
  | _ => true

def Input.checkAt (input : Input) (grammar : Grammar) (index : Nat) : Bool :=
  let q := controlOfIndex index
  (input.checkRow grammar q && input.checkRoots grammar q) && input.checkTargets grammar q

/-- Chunk-local replay. A closed instance supplies the checks for its entire index range. -/
def Input.checkRange (input : Input) (grammar : Grammar) (start count : Nat) : Bool :=
  (List.range' start count).all (input.checkAt grammar)

def Input.checkBlocks (input : Input) (grammar : Grammar) : Nat → Bool
  | 0 => true
  | count + 1 => input.checkBlocks grammar count && input.checkRange grammar (128 * count) 128

end

end Silmaril.Formats.Lemon.Semantics.Replay
