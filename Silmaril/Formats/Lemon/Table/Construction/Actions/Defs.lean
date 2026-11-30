module
public import Silmaril.Formats.Lemon.Table.Construction.Lookahead.Defs

@[expose] public section
namespace Silmaril.Formats.Lemon.Table.Construction.Actions

abbrev LogicalCell := Key × Action

/-- Reduction precedence is taken from the elaborated source production. -/
inductive Candidate where
  | shift (target : Nat)
  | reduce (id : RuleId) (priority : Option Priority)
  | accept
  | error

def Candidate.action : Candidate → Action
  | .shift s => .shift s
  | .reduce id _ => .reduce id
  | .accept => .accept
  | .error => .error

def Candidate.isShift : Candidate → Bool
  | .shift _ => true
  | _ => false

def Candidate.isAccept : Candidate → Bool
  | .accept => true
  | _ => false

def tokenPriority (g : Grammar) : Key → Option Priority
  | .terminal (.token name) => g.priorities.lookup name
  | _ => none

/-- Compare living entries in their original order. Equal nonassociative
precedence changes the shift to an error and leaves the reduction available
for subsequent comparisons. Missing precedence keeps the shift or earlier
reduction, as does an equal reduce/reduce priority. -/
def comparePair (token : Option Priority) (first second : Candidate) :
    Option Candidate × Option Candidate :=
  match first, second with
  | .shift _, .reduce _ rule =>
    match token, rule with
    | some p, some q =>
      if p.level > q.level then (some first, none)
      else if p.level < q.level then (none, some second)
      else match p.associativity with
        | .left => (none, some second)
        | .right => (some first, none)
        | .nonassoc => (some .error, some second)
    | _, _ => (some first, none)
  | .reduce _ firstRule, .reduce _ secondRule =>
    match firstRule, secondRule with
    | some p, some q => if p.level < q.level then (none, some second) else (some first, none)
    | _, _ => (some first, none)
  | _, _ => (some first, some second)

/-- Visit later living entries in order. Once the current entry is removed,
its remaining comparisons have no effect. -/
def compareLater (token : Option Priority) (first : Candidate) :
    List Candidate → Option Candidate × List Candidate
  | [] => (some first, [])
  | second :: rest =>
    let (left, right) := comparePair token first second
    let (kept, tail) := match left with
      | none => (none, rest)
      | some next => compareLater token next rest
    (kept, right.toList ++ tail)

def resolve (token : Option Priority) : Nat → List Candidate → List Action
  | 0, _ | _, [] => []
  | fuel + 1, first :: rest =>
    let (kept, later) := compareLater token first rest
    (kept.map Candidate.action).toList ++ resolve token fuel later

def survivors (g : Grammar) (key : Key) (candidates : List Candidate) : List Action :=
  resolve (tokenPriority g key) candidates.length candidates

/-- The ordered conflict pass visits the surviving head, then the remaining
live list produced by its comparisons. -/
inductive Resolution (token : Option Priority) : List Candidate → List Action → Prop
  | nil : Resolution token [] []
  | next {first rest actions} :
      Resolution token (compareLater token first rest).2 actions →
      Resolution token (first :: rest)
        (((compareLater token first rest).1.map Candidate.action).toList ++ actions)


def terminalKeys (g : Grammar) : List Key :=
  .terminal .eof :: g.terminals.map (.terminal ∘ .token)

def shiftKeys : Slot → List Key
  | .nonterminal name => [.nonterminal name]
  | slot => slot.terminals.map (.terminal ∘ .token)

def shiftCandidates (row : Row) : List (Key × Candidate) :=
  row.edges.flatMap fun (slot, target) =>
    (shiftKeys slot).map fun key => (key, .shift target)

def acceptCandidates (g : Grammar) (lr : Witness) (state : Nat) : List (Key × Candidate) :=
  if state == lr.initial then [(.nonterminal g.start, .accept)] else []

/-- Walk the certified item order. Each completed item contributes on the
EOF and named terminal bits of its exact lookahead set. -/
def reductionCandidates (g : Grammar) (lr : Witness) (graph : Propagation.Witness)
    (state : Nat) (row : Row) : List (Key × Candidate) :=
  (row.items lr).zipIdx.flatMap fun (item, index) =>
    match item.production g with
    | some p =>
      if item.dot == p.rhs.size then
        let bits := ((graph.nodeAt ⟨state, index⟩).map (·.bits)).getD 0
        let priority := p.precedenceToken.bind (fun token => g.priorities.lookup token)
        (terminalKeys g).zipIdx.filterMap fun (key, bit) =>
          if bits.testBit bit then some (key, .reduce p.id priority) else none
      else []
    | none => []

def candidates (g : Grammar) (lr : Witness) (graph : Propagation.Witness)
    (state : Nat) (row : Row) : List (Key × Candidate) :=
  shiftCandidates row ++ acceptCandidates g lr state ++ reductionCandidates g lr graph state row

def atKey {α : Type} (entries : List (Key × α)) (key : Key) : List α :=
  entries.filterMap fun (label, action) => if label == key then some action else none

def sourceCell (g : Grammar) (lr : Witness) (graph : Propagation.Witness)
    (state : Nat) (key : Key) : List Action :=
  match lr.rowAt state with
  | none => []
  | some row => survivors g key (atKey (candidates g lr graph state row) key)

def increasing : List Nat → Bool
  | a :: b :: tail => (a < b) && increasing (b :: tail)
  | _ => true

structure RowWitness where
  /-- Sparse symbol indices in the native symbol order. -/
  keys : List Nat
  cells : List LogicalCell
  deriving Repr

structure ActionWitness where
  symbols : Array Key
  blocks : Array (Array RowWitness)
  rowCount : Nat
  deriving Repr

def ActionWitness.rowAt (w : ActionWitness) (state : Nat) : Option RowWitness :=
  if state < w.rowCount then (w.blocks[state / 32]?).bind (·[state % 32]?) else none

/-- The downstream normalization input, in source kernel order. -/
def ActionWitness.rows (w : ActionWitness) : Array (List LogicalCell) :=
  Array.ofFn (fun state : Fin w.rowCount => ((w.rowAt state).map (·.cells)).getD [])

def occurrenceAt (g : Grammar) (index : Nat) : RuleId :=
  ((g.rules[index]?).map (·.id)).getD default

def checkHeader (g : Grammar) (lr : Witness) (w : ActionWitness) : Bool :=
  (w.rowCount == lr.rowCount) &&
  decide w.symbols.toList.Nodup &&
  (terminalKeys g ++ g.rules.toList.map (Key.nonterminal ∘ Production.lhs)).all
    (fun key => w.symbols.toList.contains key) &&
  increasing (g.rules.toList.map (·.id.occurrence))

/-- The pinned profile has no overlapping shifts and accepts at its separate
start nonterminal. These conditions eliminate action-sort ties between shifts. -/
def supported (cell : List Candidate) : Bool :=
  cell.countP Candidate.isShift ≤ 1 &&
  (!cell.any Candidate.isAccept || cell.length == 1)

/-- Check coverage of the entire candidate support before resolving any
listed cell. The surviving list must agree in full, including order. -/
def checkRow (g : Grammar) (w : ActionWitness) (raw : List (Key × Candidate))
    (row : RowWitness) : Bool :=
  increasing row.keys &&
  match row.keys.mapM (fun code => w.symbols[code]?) with
  | none => false
  | some keys =>
    raw.all (fun entry => keys.contains entry.1) &&
    keys.all (fun key => supported (atKey raw key)) &&
    decide (row.cells = keys.flatMap fun key =>
      (survivors g key (atKey raw key)).map (fun action => (key, action)))

def checkRows (g : Grammar) (lr : Witness) (graph : Propagation.Witness) (w : ActionWitness)
    (start count : Nat) : Bool :=
  (List.range' start count).all fun state =>
    (lr.rowAt state).any fun source =>
      (w.rowAt state).any (checkRow g w (candidates g lr graph state source))

structure Exact (g : Grammar) (lr : Witness) (graph : Propagation.Witness)
    (w : ActionWitness) : Prop where
  size : w.rows.size = lr.rowCount
  symbolsUnique : w.symbols.toList.Nodup
  sourceSymbols : ∀ key ∈ terminalKeys g ++ g.rules.toList.map
    (Key.nonterminal ∘ Production.lhs), key ∈ w.symbols.toList
  ruleOrder : (g.rules.toList.map (·.id.occurrence)).Pairwise (· < ·)
  ordered : ∀ (state : Nat) (row : List LogicalCell), w.rows[state]? = some row →
    row.Pairwise (fun a b => w.symbols.toList.idxOf a.1 ≤ w.symbols.toList.idxOf b.1)
  supportedCells : ∀ state row, lr.rowAt state = some row → ∀ key,
    supported (atKey (candidates g lr graph state row) key) = true
  cells : ∀ state key, atKey (w.rows[state]?.getD []) key = sourceCell g lr graph state key

end Silmaril.Formats.Lemon.Table.Construction.Actions
