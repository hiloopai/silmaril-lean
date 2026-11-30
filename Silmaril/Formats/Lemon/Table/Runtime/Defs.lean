module
public import Silmaril.Formats.Lemon.Table.Defs
public import Std.Data.HashMap

/-! The effective decisions of compressed Lemon tables without an error-recovery symbol. -/
@[expose] public section
namespace Silmaril.Formats.Lemon.Table.Runtime

/-- A shift target uses the logical automaton's state identity. A rule uses
its source occurrence, independently of the C numbering of either. -/
inductive Decision where
  | shift (state : Nat)
  | shiftReduce (rule : RuleId)
  | reduce (rule : RuleId)
  | accept
  | error
  deriving Repr, Inhabited, BEq, DecidableEq

/-- What a push engine stores on its stack. A pending reduction runs on
the next lookup without inspecting the lookahead. -/
inductive Control where
  | state (id : Nat)
  | pending (rule : RuleId)
  deriving Repr, Inhabited, BEq, DecidableEq

def Decision.shiftControl? : Decision → Option Control
  | .shift state => some (.state state)
  | .shiftReduce rule => some (.pending rule)
  | _ => none

def Decision.gotoControl? : Decision → Option Control
  | .shift state => some (.state state)
  | .reduce rule => some (.pending rule)
  | _ => none

/-- C numbering prior to compression. The state list is a permutation of
logical state identities, obtained by matching LR(0) kernels. Symbol numbers
determine the scan order for choosing among equally frequent reductions. -/
structure Numbering where
  states : Array Nat
  symbols : Array Key

structure Row where
  direct : Array (Option Decision)
  default : Decision
  deriving Inhabited

structure Tables where
  /-- Packed state number to logical state identity, excluding elided states. -/
  retained : Array Nat
  /-- Rows indexed by logical identity, with no runtime row for an elided state. -/
  rows : Array (Option Row)
  autoReduce : Array (Option RuleId)
  /-- Runtime rule number to source occurrence. -/
  rules : Array RuleId
  codes : Std.HashMap Key Nat
  fallback : List (String × String)
  wildcard : Option String

def Tables.direct (table : Tables) (state : Nat) (key : Key) : Option Decision := do
  let row ← table.rows[state]?.join
  let code ← table.codes[key]?
  row.direct[code]?.join

/-- Terminal lookup shared by normalized tables and finite table views. -/
def terminalLookup (known : Lookahead → Bool) (rowDefault : Nat → Option Decision)
    (direct : Nat → Lookahead → Option Decision) (fallback : List (String × String))
    (wildcard : Option String) (control : Control) (input : Lookahead) : Option Decision :=
  match control with
  | .pending rule => some (.reduce rule)
  | .state id =>
    if known input then do
      let otherwise ← rowDefault id
      return effectiveLookup (direct id) fallback wildcard otherwise input
    else none

def Tables.terminal (table : Tables) : Control → Lookahead → Option Decision :=
  terminalLookup (fun input => table.codes.contains (.terminal input))
    (fun state => table.rows[state]?.join.map Row.default)
    (fun state input => table.direct state (.terminal input)) table.fallback table.wildcard

/-- Outside the goto domain a parser without an error symbol has no
specified C result. In particular, a goto miss does not consult the default. -/
def Tables.goto (table : Tables) (state : Nat) (name : String) : Option Decision :=
  table.direct state (.nonterminal name)

/-- The arrays emitted by Lemon. Offsets are signed, including the
sentinel for an absent goto row. Lookahead padding can outlast actions. -/
structure Packed where
  actions : Array Nat
  tags : Array Nat
  shifts : Array Int
  gotos : Array Int
  defaults : Array Nat

/-- A shared-array cell exists only when its lookahead tag matches the
query. The action code in a matching cell can encode an explicit error. -/
def Packed.slot (packed : Packed) (offset : Int) (symbol : Nat) : Option Nat :=
  let index := offset + (symbol : Int)
  if index < 0 then none
  else if packed.tags[index.toNat]? == some symbol then packed.actions[index.toNat]?
  else none

def Packed.terminalSlot (packed : Packed) (state symbol : Nat) : Option Nat :=
  packed.shifts[state]?.bind (fun offset => packed.slot offset symbol)

def Packed.gotoSlot (packed : Packed) (state symbol : Nat) : Option Nat :=
  packed.gotos[state]?.bind (fun offset => packed.slot offset symbol)

/-- Action numbering emitted by this Lemon pin. The gap after the retained
states and the unused-slot marker have no effective decision. -/
def Tables.decode (table : Tables) (code : Nat) : Option Decision :=
  let logicalStates := table.rows.size
  let error := logicalStates + table.rules.size
  let firstReduce := error + 3
  if code < logicalStates then table.retained[code]?.map .shift
  else if code < error then table.rules[code - logicalStates]?.map .shiftReduce
  else if code == error then some .error
  else if code == error + 1 then some .accept
  else if firstReduce ≤ code then table.rules[code - firstReduce]?.map .reduce
  else none

end Silmaril.Formats.Lemon.Table.Runtime
