module
public import Silmaril.Formats.Lemon.Semantics.Execution.Defs

namespace Silmaril.Formats.Lemon.Semantics

open Table (Key Lookahead)
open Table.Runtime (PushControl PushTable)

@[expose] public section

/-- The union of the two finite control domains. A pending reduction with an
unknown occurrence and a state outside the row array have no runtime decision. -/
def Agreement.controls (table : PushTable) (policy : Policy PushControl) : List PushControl :=
  .accept :: (List.range table.tables.rows.size).map (fun n => .lookup (.state n)) ++
    table.productions.keys.map (fun id => .lookup (.pending id)) ++ policy.rows.map Prod.fst

def Agreement.checkRuntimeKey (policy : Policy PushControl) : Key → Bool
  | .terminal look => knownInput policy.grammar look
  | .nonterminal _ => true

def Agreement.checkAlphabet (table : PushTable) (policy : Policy PushControl) : Bool :=
  policy.inputs.all (fun look => table.tables.codes.contains (.terminal look)) &&
    table.tables.codes.keys.all (checkRuntimeKey policy)

def Agreement.checkDecision (table : PushTable) (policy : Policy PushControl)
    (q : PushControl) (look : Lookahead) : Bool :=
  Decidable.decide (table.decide q (keyInput look) = policy.decision q look) &&
    match (policy.select q look).2 with
    | .shift target => table.validTarget target
    | _ => true

def Agreement.checkRow (table : PushTable) (policy : Policy PushControl) (q : PushControl) : Bool :=
  policy.inputs.all (checkDecision table policy q)

def Agreement.checkGotos (table : PushTable) (policy : Policy PushControl) : Bool :=
  policy.rows.all (fun (q, row) => row.gotos.all (fun (lhs, target) =>
    Decidable.decide (table.gotoLhs q lhs = target) && table.validTarget target))

/-- Check the complete finite boundary, storing neither an effective decision
matrix nor a decision per token stream. The theorem also covers keys and
controls outside both domains. -/
def Agreement.check (table : PushTable) (policy : Policy PushControl) : Bool :=
  Decidable.decide (policy.initial = .lookup (.state 0)) &&
    checkAlphabet table policy &&
    (controls table policy).all (checkRow table policy) &&
    policy.grammar.rules.all (fun prod => Decidable.decide (table.productions[prod.id]? = some prod)) &&
    checkGotos table policy

end

end Silmaril.Formats.Lemon.Semantics
