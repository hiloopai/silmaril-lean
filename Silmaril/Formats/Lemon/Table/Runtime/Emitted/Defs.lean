module
public import Silmaril.Formats.Lemon.Table.Runtime.Push.Defs

/-! Packed data and control for the pinned Lemon template with one fallback
and without an error-recovery symbol. -/
@[expose] public section
namespace Silmaril.Formats.Lemon.Table.Runtime.Emitted

structure ActionCodes where
  maxShift : Nat
  minShiftReduce : Nat
  maxShiftReduce : Nat
  error : Nat
  accept : Nat
  noAction : Nat
  minReduce : Nat
  maxReduce : Nat

structure SparseRow where
  state : Nat
  default : Decision
  cells : List (Nat × Decision)
  deriving DecidableEq

/-- Each chunk contains consecutive retained C states in increasing C order.
The identities name their corresponding logical states. -/
structure PackedRow where
  state : Nat
  shiftOffset : Int
  gotoOffset : Option Int
  default : Nat

structure PackedSource where
  actions : List Nat
  lookaheads : List Nat
  rows : List (List PackedRow)
  actionCodes : ActionCodes
  terminals : Nat
  symbols : Array Key
  states : Array Nat
  rules : Array RuleId
  fallback : List Nat
  wildcard : Option Nat
  lhs : List Nat
  negArity : List Int

/-- A normalized Lean snapshot restricted to the fields used by the push
adapter. Symbol codes index the sparse row cells. -/
structure Snapshot where
  states : Array Nat
  rules : Array RuleId
  symbols : Array Key
  fallback : List (String × String)
  wildcard : Option String
  logicalStateCount : Nat
  rows : List (List SparseRow)

/-- A present cell in the action array and its parallel lookahead tag.
The tag padding after the last action has no corresponding cell. -/
def PackedSource.slots (source : PackedSource) : List (Nat × Nat) :=
  source.actions.zip source.lookaheads

/-- The absolute C index is signed until the nonnegativity check. A matching
lookahead tag is required even for a row with a default reduction. -/
def PackedSource.slot (source : PackedSource) (offset : Int) (symbol : Nat) : Option Nat :=
  let index := offset + (symbol : Int)
  if index < 0 then none
  else do
    let (action, tag) ← source.slots[index.toNat]?
    if tag == symbol then some action else none

/-- Scan a consecutive window in the shared arrays, recording only tagged
hits. The first symbol is the code corresponding to the start of the window. -/
def scan (symbol count : Nat) : List (Nat × Nat) → List (Nat × Nat) :=
  match count with
  | 0 => fun _ => []
  | count + 1 => fun
    | [] => []
    | (action, tag) :: rest =>
      let tail := scan (symbol + 1) count rest
      if tag == symbol then (symbol, action) :: tail else tail

def PackedSource.window (source : PackedSource) (offset : Int) (lo hi : Nat) :
    List (Nat × Nat) :=
  let first := max lo (-offset).toNat
  scan first (hi - first) (source.slots.drop (offset + (first : Int)).toNat)

/-- Terminal actions retain shift-reduce as a separate instruction. Storing
that shift adds `YY_MIN_REDUCE - YY_MIN_SHIFTREDUCE` in the C template. -/
def PackedSource.decode (source : PackedSource) (code : Nat) : Option Decision :=
  let bounds := source.actionCodes
  if code ≤ bounds.maxShift then source.states[code]?.map .shift
  else if bounds.minShiftReduce ≤ code && code ≤ bounds.maxShiftReduce then
    source.rules[code - bounds.minShiftReduce]?.map .shiftReduce
  else if bounds.minReduce ≤ code && code ≤ bounds.maxReduce then
    source.rules[code - bounds.minReduce]?.map .reduce
  else if code == bounds.accept then some .accept
  else if code == bounds.error then some .error
  else none

/-- A missing or untagged goto is outside the C domain in the absence of
`YYERRORSYMBOL`. A tagged goto already contains the final compressed action. -/
def PackedSource.gotoCode (source : PackedSource) (row : PackedRow) (symbol : Nat) : Option Nat :=
  row.gotoOffset.bind fun offset => source.slot offset symbol

def symbolToken (symbols : Array Key) (code : Nat) : Option String :=
  match symbols[code]? with
  | some (.terminal (.token name)) => some name
  | _ => none

def PackedSource.fallbackNames (source : PackedSource) : List (String × String) :=
  source.fallback.zipIdx.filterMap fun (target, code) => do
    return (← symbolToken source.symbols code, ← symbolToken source.symbols target)

def PackedSource.wildcardName (source : PackedSource) : Option String :=
  source.wildcard.bind (symbolToken source.symbols)

/-- Structural insertion keeps the closed certificates reducible in the kernel. -/
def insertOrdered {α : Type} (before : α → α → Bool) (value : α) : List α → List α
  | [] => [value]
  | first :: rest =>
    if before value first then value :: first :: rest
    else first :: insertOrdered before value rest

def orderBy {α : Type} (before : α → α → Bool) : List α → List α
  | [] => []
  | first :: rest => insertOrdered before first (orderBy before rest)

def PackedSource.ruleShapes (source : PackedSource) : List (RuleId × Option String × Int) :=
  let shapes := source.lhs.zipWith (fun (code : Nat) arity =>
    ((match source.symbols[code]? with
     | some (Key.nonterminal name) => some name
     | _ => none), arity)) source.negArity
  orderBy (fun a b => a.1.occurrence ≤ b.1.occurrence) (source.rules.toList.zip shapes)

def productionShapes (productions : Array Production) : List (RuleId × Option String × Int) :=
  productions.toList.map fun rule => (rule.id, some rule.lhs, -(rule.rhs.size : Int))

/-- The two ranges are disjoint. In particular a terminal tag in a goto
window (or a nonterminal tag in a shift window) cannot supply an entry. -/
def PackedSource.decodeRow (source : PackedSource) (row : PackedRow) : Option SparseRow := do
  let terminalCells := source.window row.shiftOffset 0 source.terminals
  let gotoCells := (row.gotoOffset.map fun offset =>
    source.window offset source.terminals source.symbols.size).getD []
  let cells ← (terminalCells ++ gotoCells).mapM fun (symbol, code) => do
    return (symbol, ← source.decode code)
  return ⟨row.state, ← source.decode row.default, cells⟩

def PackedSource.snapshot (source : PackedSource) (logicalStateCount : Nat)
    (rows : List (List SparseRow)) : Snapshot :=
  ⟨source.states, source.rules, source.symbols, source.fallbackNames, source.wildcardName,
    logicalStateCount, rows⟩

/-- Reinsert the omitted cells. Absent logical states keep no runtime row.
The auto-reduce map was consumed during compression and is unused by push. -/
def Snapshot.tables (snapshot : Snapshot) : Tables := Id.run do
  let mut rows := Array.replicate snapshot.logicalStateCount none
  for row in snapshot.rows.flatten do
    let mut direct := Array.replicate snapshot.symbols.size none
    for (symbol, action) in row.cells do
      direct := direct.setIfInBounds symbol (some action)
    rows := rows.setIfInBounds row.state (some ⟨direct, row.default⟩)
  let codes := ({} : Std.HashMap Key Nat).insertMany
    (snapshot.symbols.toList.zipIdx)
  return ⟨snapshot.states, rows, #[], snapshot.rules, codes, snapshot.fallback, snapshot.wildcard⟩

/-- Give the source and the normalizer's fallback maps a common order.
With unique keys this preserves every fallback lookup. -/
def Snapshot.canonical (snapshot : Snapshot) : Snapshot :=
  { snapshot with fallback := orderBy (fun a b => compare a.1 b.1 != .gt) snapshot.fallback }

def Snapshot.pushTable (snapshot : Snapshot) (grammar : Grammar) : PushTable :=
  snapshot.canonical.tables.forPush grammar

/-- Lower the source tables to the shared abstract push interface. The
caller supplies the Lean productions whose source identities, LHS and arities
are certified separately against the emitted rule arrays. -/
def PackedSource.pushTable (source : PackedSource) (logicalStateCount : Nat)
    (grammar : Grammar) : Option PushTable :=
  if source.ruleShapes = productionShapes grammar.rules then do
    let rows ← source.rows.mapM (·.mapM source.decodeRow)
    return (source.snapshot logicalStateCount rows).pushTable grammar
  else none

open Silmaril.Formats.Lemon.Runtime (Hooks Input Machine Parser Report runPush)

/-- An explicit sequence of push calls. Each call supplies its own decision
budget and extra argument. The caller chooses which calls to make, including EOF. -/
def runPushes {C A T V W O : Type} (machine : Machine PushControl Key RuleId T V)
    (hooks : Hooks C A PushControl Key RuleId T V W O) (capacity : Nat) :
    List (Nat × Input Key T × A) → Parser C A PushControl Key V → W →
      List (Report (Parser C A PushControl Key V) W Key RuleId O)
  | [], _, _ => []
  | (fuel, input, extra) :: requests, parser, world =>
    let report := runPush machine hooks capacity fuel input extra parser world
    report :: runPushes machine hooks capacity requests report.state report.world

end Silmaril.Formats.Lemon.Table.Runtime.Emitted
