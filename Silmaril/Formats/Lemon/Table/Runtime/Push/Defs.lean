module
public import Silmaril.Formats.Lemon.Table.Runtime.Defs
public import Silmaril.Formats.Lemon.Runtime.Execution.Defs

/-! Adapt effective packed-table decisions to the abstract Lemon push interface.
Only control decisions see fallback and wildcard. Values and effects belong to the hooks. -/
@[expose] public section
namespace Silmaril.Formats.Lemon.Table.Runtime

open Silmaril.Formats.Lemon.Runtime (Input Machine)

inductive PushControl where
  | lookup (control : Control)
  /-- The start production was placed on the stack with the accept action as its goto. -/
  | accept
  /-- An inconsistent table, underflow, or transition outside the modeled profile. -/
  | invalid
  deriving Repr, Inhabited, DecidableEq, BEq

/-- The grammar metadata and normalized rows are from the same source configuration.
Rules are indexed by stable source occurrence, including across guards. -/
structure PushTable where
  tables : Tables
  productions : Std.HashMap RuleId Production

def Tables.forPush (table : Tables) (grammar : Grammar) : PushTable :=
  ⟨table, ({} : Std.HashMap RuleId Production).insertMany
    (grammar.rules.toList.map fun production => (production.id, production))⟩

/-- EOF is represented by the separate input constructor so its original payload is retained. -/
def terminalInput {T : Type} (name : String) (payload : T) : Input Key T :=
  .token (.terminal (.token name)) payload

/-- The part of a normalized table used by the bounded push adapter.
A finite certificate can supply these queries using a list of checked cells. -/
structure PushQueries where
  known : Lookahead → Bool
  terminal : Control → Lookahead → Option Decision
  production : RuleId → Option Production
  gotoAction : Nat → String → Option Decision
  retained : Nat → Bool

def PushTable.queries (table : PushTable) : PushQueries where
  known key := table.tables.codes.contains (.terminal key)
  terminal := table.tables.terminal
  production rule := table.productions[rule]?
  gotoAction := table.tables.goto
  retained state := (table.tables.rows[state]?.join).isSome

def PushQueries.decideKey (table : PushQueries) (control : PushControl) (key : Lookahead) :
    Silmaril.Formats.Lemon.Runtime.Decision PushControl RuleId :=
  if !table.known key then .invalid
  else match control with
  | .accept => .accept
  | .invalid => .invalid
  | .lookup state =>
    match table.terminal state key with
    | some (.shift target) => .shift (.lookup (.state target))
    | some (.shiftReduce rule) => .shift (.lookup (.pending rule))
    | some (.reduce rule) =>
      match table.production rule with
      | some production => .reduce rule production.rhs.size
      | none => .invalid
    | some .accept => .accept
    | some .error => .error
    | none => .invalid

def PushQueries.decide {T : Type} (table : PushQueries) (control : PushControl)
    (input : Input Key T) : Silmaril.Formats.Lemon.Runtime.Decision PushControl RuleId :=
  match input with
  | .eof _ => table.decideKey control .eof
  | .token (.terminal (.token name)) _ => table.decideKey control (.token name)
  | _ => .invalid

def PushQueries.gotoLhs (table : PushQueries) (base : PushControl) (lhs : String) : PushControl :=
  match base with
  | .lookup (.state state) =>
    match table.gotoAction state lhs with
    | some (.shift target) => .lookup (.state target)
    | some (.reduce next) => .lookup (.pending next)
    | some .accept => .accept
    | _ => .invalid
  | _ => .invalid

def PushQueries.goto (table : PushQueries) (rule : RuleId) (base : PushControl) : PushControl :=
  match table.production rule with
  | none => .invalid
  | some production => table.gotoLhs base production.lhs

def PushQueries.validTarget (table : PushQueries) : PushControl → Bool
  | .lookup (.state id) => table.retained id
  | .lookup (.pending rule) => (table.production rule).isSome
  | .accept => true
  | .invalid => false

def PushQueries.machine {T V : Type} (table : PushQueries) (shiftValue : T → V) :
    Machine PushControl Key RuleId T V where
  initial := .lookup (.state 0)
  decide := table.decide
  shiftValue := shiftValue
  lhs rule := .nonterminal (((table.production rule).map Production.lhs).getD "")
  goto := table.goto
  validTarget := table.validTarget

abbrev PushTable.decide {T : Type} (table : PushTable) := table.queries.decide (T := T)

abbrev PushTable.gotoLhs (table : PushTable) := table.queries.gotoLhs

abbrev PushTable.goto (table : PushTable) := table.queries.goto

abbrev PushTable.validTarget (table : PushTable) := table.queries.validTarget

def PushTable.machine {T V : Type} (table : PushTable) (shiftValue : T → V) :
    Machine PushControl Key RuleId T V :=
  table.queries.machine shiftValue

end Silmaril.Formats.Lemon.Table.Runtime
