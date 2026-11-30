module
public import Silmaril.Formats.Lemon.Semantics.Execution.Replay.Defs

namespace Silmaril.Formats.Lemon.Table.Runtime.Normalization

open Silmaril.Formats.Lemon.Semantics.Replay (Input StateRow production)

@[expose] public section

abbrev LogicalCell := Key × Action

/-- Indices used by an LR witness and the sparse runtime can enumerate the
same states in different orders. Reindex shifts along with their rows. -/
structure StateOrder where
  toRuntime : Array Nat
  toSource : Array Nat

def StateOrder.relabelAction (order : StateOrder) : Action → Action
  | .shift target => .shift order.toRuntime[target]!
  | action => action

def StateOrder.relabel (order : StateOrder) (source : Array (List LogicalCell)) :
    Array (List LogicalCell) :=
  order.toSource.map fun index =>
    (source[index]?.getD []).map fun (key, action) => (key, order.relabelAction action)

/-- Interpret one row in runtime order using the source witness's indexed
accessor. This avoids rebuilding the entire array for each replay window. -/
def StateOrder.rowAt (order : StateOrder) (source : Nat → Option (List LogicalCell))
    (index : Nat) : Option (List LogicalCell) :=
  order.toSource[index]?.map fun old =>
    ((source old).getD []).map fun (key, action) => (key, order.relabelAction action)

def StateOrder.checkShape (order : StateOrder) (count : Nat) : Bool :=
  decide (order.toRuntime.size = count ∧ order.toSource.size = count ∧
    order.toRuntime[0]? = some 0)

def StateOrder.checkIndex (order : StateOrder) (index : Nat) : Bool :=
  decide ((order.toRuntime[index]?.bind fun j => order.toSource[j]?) = some index ∧
    (order.toSource[index]?.bind fun j => order.toRuntime[j]?) = some index)

def StateOrder.check (order : StateOrder) (count : Nat) : Bool :=
  order.checkShape count && (List.range count).all order.checkIndex

def StateOrder.checkRange (order : StateOrder) (size start count : Nat) : Bool :=
  (List.range' start count).all fun i => if i < size then order.checkIndex i else true

def StateOrder.checkBlocks (order : StateOrder) (size : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => order.checkBlocks size n && order.checkRange size (32 * n) 32

structure StateOrder.Exact (order : StateOrder) (count : Nat) : Prop where
  sizes : order.toRuntime.size = count ∧ order.toSource.size = count
  initial : order.toRuntime[0]? = some 0
  forward : ∀ index < count, (order.toRuntime[index]?.bind fun j => order.toSource[j]?) = some index
  backward : ∀ index < count, (order.toSource[index]?.bind fun j => order.toRuntime[j]?) = some index

/-- Rows are supplied in symbol order. Within a symbol the input retains
the order of the surviving precedence actions. -/
def checkOrder (symbols : List Key) : Nat → List LogicalCell → Bool
  | _, [] => true
  | previous, (key, _) :: cells =>
    let position := symbols.idxOf key
    decide (previous ≤ position) && checkOrder symbols position cells

def eligibleReduction (grammar : Grammar) (action : Action) : Option RuleId :=
  match action with
  | .reduce id => (production grammar id).bind fun rule =>
      if rule.lhs = grammar.start then none else some id
  | _ => none

def onWildcard (grammar : Grammar) : LogicalCell → Bool
  | (.terminal (.token name), .shift _) => grammar.wildcard == some name
  | _ => false

def eligibleRules (grammar : Grammar) (ordered : List LogicalCell) : List RuleId :=
  ordered.filterMap (eligibleReduction grammar ∘ Prod.snd)

def frequency (rules : List RuleId) (id : RuleId) : Nat :=
  rules.countP (· == id)

/-- Select the first maximum frequency in Lemon's ordered list, counting
eligible reduction occurrences before removing any cells. -/
def defaultChoice (grammar : Grammar) (ordered : List LogicalCell) : Option RuleId :=
  if ordered.any (onWildcard grammar) then none
  else
    let rules := eligibleRules grammar ordered
    let maximum := (rules.map (frequency rules)).foldl max 0
    rules.find? (fun id => frequency rules id == maximum)

def residual (default : Option RuleId) (ordered : List LogicalCell) : List LogicalCell :=
  ordered.filter fun (_, action) => match action with
    | .reduce id => default != some id
    | _ => true

def autoReduction (default : Option RuleId) (cells : List LogicalCell) : Option RuleId :=
  if cells.any (fun (_, action) => match action with
      | .shift _ | .reduce _ => true
      | _ => false) then none
  else default

structure PreparedRow where
  cells : List LogicalCell
  default : Option RuleId
  autoReduce : Option RuleId
  deriving Inhabited

def prepareRow (grammar : Grammar) (ordered : List LogicalCell) : PreparedRow :=
  let default := defaultChoice grammar ordered
  let cells := residual default ordered
  ⟨cells, default, autoReduction default cells⟩

def substitute (rows : Nat → Option PreparedRow) : Action → Decision
  | .shift target => (((rows target).bind (·.autoReduce)).map .shiftReduce).getD (.shift target)
  | .reduce id => .reduce id
  | .accept => .accept
  | .error => .error

def substitutions (rows : Nat → Option PreparedRow) (row : PreparedRow) : List (Key × Decision) :=
  row.cells.map fun (key, action) => (key, substitute rows action)

def unary (rule : Production) : Bool :=
  !rule.hasCode && rule.rhs.size == 1

def isShiftReduce : Decision → Bool
  | .shiftReduce _ => true
  | _ => false

/-- A nonterminal goto follows the same exposed row throughout. A folded
step must be the actual auto-reduction reached by the current symbol.
The remaining decision can be a pending reduction or a plain action. -/
inductive GotoReplay (grammar : Grammar) (lookup : String → Option Decision) :
    String → Decision → List FoldStep → Decision → Prop where
  | plain {rhs action} (direct : isShiftReduce action = false) :
      GotoReplay grammar lookup rhs action [] action
  | pending {rhs id rule} (found : production grammar id = some rule)
      (blocked : unary rule = false) :
      GotoReplay grammar lookup rhs (.shiftReduce id) [] (.reduce id)
  | fold {rhs id rule next steps result} (found : production grammar id = some rule)
      (transparent : rule.hasCode = false) (shape : rule.rhs = #[.nonterminal rhs])
      (advance : rule.lhs ≠ rhs) (jump : lookup rule.lhs = some next)
      (tail : GotoReplay grammar lookup rule.lhs next steps result) :
      GotoReplay grammar lookup rhs (.shiftReduce id) (⟨id, rule.lhs⟩ :: steps) result

def checkGoto (grammar : Grammar) (lookup : String → Option Decision)
    (rhs : String) (action : Decision) (steps : List FoldStep) (result : Decision) : Bool :=
  match action with
  | .shiftReduce id =>
    match production grammar id with
    | none => false
    | some rule =>
      if unary rule then
        match steps, lookup rule.lhs with
        | step :: tail, some next =>
          decide (step.rule = id ∧ step.lhs = rule.lhs ∧
            rule.rhs = #[.nonterminal rhs] ∧ rule.lhs ≠ rhs) &&
            checkGoto grammar lookup rule.lhs next tail result
        | _, _ => false
      else steps.isEmpty && decide (result = .reduce id)
  | _ => steps.isEmpty && decide (result = action)
termination_by structural steps

def namedAction (row : StateRow) : Key → Option Decision
  | .terminal look => row.direct.lookup look
  | .nonterminal lhs => row.gotos.lookup lhs

/-- The final insertion at a surviving symbol supplies the public direct
cell. An intermediate unary goto copies the first LHS action in that row. -/
def cellImage (grammar : Grammar) (base : List (Key × Decision)) (folds : String → List FoldStep)
    (row : StateRow) (key : Key) : Prop :=
  match base.reverse.lookup key, namedAction row key with
  | none, none => true
  | some action, some result =>
    match key with
    | .terminal _ => result = action
    | .nonterminal lhs => GotoReplay grammar (fun name => base.lookup (.nonterminal name))
        lhs action (folds lhs) result
  | _, _ => False

def checkCell (grammar : Grammar) (base : List (Key × Decision)) (folds : String → List FoldStep)
    (row : StateRow) (key : Key) : Bool :=
  match base.reverse.lookup key, namedAction row key with
  | none, none => true
  | some action, some result =>
    match key with
    | .terminal _ => decide (result = action)
    | .nonterminal lhs => checkGoto grammar (fun name => base.lookup (.nonterminal name))
        lhs action (folds lhs) result
  | _, _ => false

def rowKeys (base : List (Key × Decision)) (row : StateRow) : List Key :=
  base.map Prod.fst ++ row.direct.map (.terminal ∘ Prod.fst) ++ row.gotos.map (.nonterminal ∘ Prod.fst)

def checkRow (grammar : Grammar) (rows : Nat → Option PreparedRow) (data : Input) (index : Nat) : Bool :=
  let prepared := (rows index).getD default
  match data.state index with
  | none => prepared.autoReduce.isSome
  | some row =>
    let base := substitutions rows prepared
    let folds := data.fold (.lookup (.state index))
    decide (row.default = (prepared.default.map .reduce).getD .error ∧
      (row.direct.map Prod.fst).Nodup ∧ (row.gotos.map Prod.fst).Nodup) &&
      (rowKeys base row).all (checkCell grammar base folds row)

def rowImage (grammar : Grammar) (rows : Nat → Option PreparedRow) (data : Input) (index : Nat) : Prop :=
  let prepared := (rows index).getD default
  match data.state index with
  | none => prepared.autoReduce.isSome = true
  | some row =>
    let base := substitutions rows prepared
    let folds := data.fold (.lookup (.state index))
    (row.default = (prepared.default.map .reduce).getD .error ∧
      (row.direct.map Prod.fst).Nodup ∧ (row.gotos.map Prod.fst).Nodup) ∧
      ∀ key, cellImage grammar base folds row key

def checkLogicalRow (grammar : Grammar) (symbols : List Key) (stateCount : Nat)
    (cells : List LogicalCell) : Bool :=
  checkOrder symbols 0 cells && cells.all (fun (key, action) =>
    symbols.contains key && match action with
    | .shift target => decide (target < stateCount)
    | .reduce id => (production grammar id).isSome
    | _ => true)

structure LogicalRow (grammar : Grammar) (symbols : List Key) (stateCount : Nat)
    (cells : List LogicalCell) : Prop where
  ordered : cells.Pairwise (fun left right => symbols.idxOf left.1 ≤ symbols.idxOf right.1)
  wellNamed : ∀ cell ∈ cells, cell.1 ∈ symbols ∧ match cell.2 with
    | .shift target => target < stateCount
    | .reduce id => (production grammar id).isSome = true
    | _ => True

def checkShape (stateCount : Nat) (symbols : List Key) (data : Input) : Bool :=
  decide (symbols.Nodup ∧ data.limit ≤ 2 * stateCount + 2) && (data.state 0).isSome

/-- Compute the local default only for rows needed by the current window. -/
def prepare (grammar : Grammar) (logical : Array (List LogicalCell)) (index : Nat) :
    Option PreparedRow :=
  logical[index]?.map (prepareRow grammar)

def checkRangeUsing (grammar : Grammar) (symbols : List Key) (stateCount : Nat)
    (logical : Nat → Option (List LogicalCell)) (data : Input) (start count : Nat) : Bool :=
  let prepared := fun index => (logical index).map (prepareRow grammar)
  (List.range' start count).all fun index =>
    if index < stateCount then
      (logical index).any (checkLogicalRow grammar symbols stateCount) &&
        checkRow grammar prepared data index
    else true

def checkRange (grammar : Grammar) (symbols : List Key) (logical : Array (List LogicalCell))
    (data : Input) (start count : Nat) : Bool :=
  checkRangeUsing grammar symbols logical.size (fun index => logical[index]?) data start count

def checkBlocks (grammar : Grammar) (symbols : List Key) (logical : Array (List LogicalCell))
    (data : Input) : Nat → Bool
  | 0 => true
  | n + 1 => checkBlocks grammar symbols logical data n &&
      checkRange grammar symbols logical data (32 * n) 32

def checkFoldScope (data : Input) : Bool :=
  decide ((data.folds.map Prod.fst).Nodup) && data.folds.all fun ((control, lhs), steps) =>
    match control with
    | .lookup (.state id) =>
      !steps.isEmpty && ((data.state id).bind fun row => row.gotos.lookup lhs).isSome
    | _ => false

/-- All finite logical action rows, without intermediate LR-item obligations.
The supplied symbol order is the order used for compression ties. The
sparse input supplies its retained state set, and each elision must be an
auto-reduction. -/
structure Image (grammar : Grammar) (symbols : List Key) (logical : Array (List LogicalCell))
    (data : Input) : Prop where
  boundaries : (symbols.Nodup ∧ data.limit ≤ 2 * logical.size + 2) ∧
    (data.state 0).isSome = true
  states : ∀ index (bound : index < logical.size),
    LogicalRow grammar symbols logical.size logical[index] ∧
      rowImage grammar (prepare grammar logical) data index
  outside : ∀ index ≥ logical.size, data.state index = none
  foldKeys : (data.folds.map Prod.fst).Nodup
  folds : ∀ entry ∈ data.folds, ∃ state,
    entry.1.1 = .lookup (.state state) ∧ entry.2 ≠ [] ∧
      ((data.state state).bind fun row => row.gotos.lookup entry.1.2).isSome = true

end

end Silmaril.Formats.Lemon.Table.Runtime.Normalization
