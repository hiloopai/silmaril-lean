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

def PushTable.decide {T : Type} (table : PushTable) (control : PushControl)
    (input : Input Key T) : Silmaril.Formats.Lemon.Runtime.Decision PushControl RuleId :=
  let key := match input with
    | .eof _ => some Lookahead.eof
    | .token (.terminal (.token name)) _ => some (.token name)
    | _ => none
  match key with
  | none => .invalid
  | some key =>
    if !table.tables.codes.contains (.terminal key) then .invalid
    else match control with
    | .accept => .accept
    | .invalid => .invalid
    | .lookup state =>
      match table.tables.terminal state key with
      | some (.shift target) => .shift (.lookup (.state target))
      | some (.shiftReduce rule) => .shift (.lookup (.pending rule))
      | some (.reduce rule) =>
        match table.productions[rule]? with
        | some production => .reduce rule production.rhs.size
        | none => .invalid
      | some .accept => .accept
      | some .error => .error
      | none => .invalid

def PushTable.goto (table : PushTable) (rule : RuleId) (base : PushControl) : PushControl :=
  match base, table.productions[rule]? with
  | .lookup (.state state), some production =>
    match table.tables.goto state production.lhs with
    | some (.shift target) => .lookup (.state target)
    | some (.reduce next) => .lookup (.pending next)
    | some .accept => .accept
    | _ => .invalid
  | _, _ => .invalid

def PushTable.validTarget (table : PushTable) : PushControl → Bool
  | .lookup (.state id) => (table.tables.rows[id]?.join).isSome
  | .lookup (.pending rule) => table.productions.contains rule
  | .accept => true
  | .invalid => false

def PushTable.machine {T V : Type} (table : PushTable) (shiftValue : T → V) :
    Machine PushControl Key RuleId T V where
  initial := .lookup (.state 0)
  decide := table.decide
  shiftValue := shiftValue
  lhs rule := .nonterminal ((table.productions[rule]?.map Production.lhs).getD "")
  goto := table.goto
  validTarget := table.validTarget

end Silmaril.Formats.Lemon.Table.Runtime
