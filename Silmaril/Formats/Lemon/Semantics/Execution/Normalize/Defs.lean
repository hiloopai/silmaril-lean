module
public import Silmaril.Formats.Lemon.Semantics.Execution.Defs
public import Silmaril.Formats.Lemon.Table.Runtime.Normalize.Defs

namespace Silmaril.Formats.Lemon.Semantics

open Table (Grammar Key)
open Table.Runtime (Decision GotoFold PushControl Tables)

/-- A shift into an auto-reduce state leaves a pending reduction on the stack. -/
private def terminalAction : Decision → Action PushControl
  | .shift state => .shift (.lookup (.state state))
  | .shiftReduce rule => .shift (.lookup (.pending rule))
  | .reduce rule => .reduce rule
  | .accept => .accept
  | .error => .error

private def gotoTarget : Decision → Option PushControl
  | .shift state => some (.lookup (.state state))
  | .reduce rule => some (.lookup (.pending rule))
  | .accept => some .accept
  | _ => none

/-- Assemble the sparse grammar policy after normalization. A goto still uses
the original LHS for table lookup, while its edge label is the last LHS of
the reconstructed fold. Pending controls are present for every source rule. -/
public def Policy.ofNormalized (grammar : Grammar) (symbols : Array Key) (table : Tables)
    (folds : Array GotoFold) : Except String (Policy PushControl) := do
  let mut policy : Policy PushControl := {
    grammar := grammar
    initial := .lookup (.state 0)
    rows := [(.accept, ⟨[], .accept, []⟩)]
    edges := []
    folds := folds.toList.map fun fold => ((.lookup (.state fold.state), fold.rhs), fold.steps) }
  for prod in grammar.rules do
    policy := { policy with rows := (.lookup (.pending prod.id), ⟨[], .reduce prod.id, []⟩) :: policy.rows }
  for state in table.retained do
    let some row := table.rows[state]?.join | throw s!"missing retained state {state}"
    let source := PushControl.lookup (.state state)
    let mut direct := []
    let mut gotos := []
    for key in symbols do
      if let some cell := table.direct state key then
        match key with
        | .terminal look =>
          let action := terminalAction cell
          direct := (look, action) :: direct
          if let .shift target := action then
            policy := { policy with edges := (source, key, target) :: policy.edges }
        | .nonterminal name =>
          let some target := gotoTarget cell | throw s!"malformed goto in state {state} on {name}"
          gotos := (name, target) :: gotos
          policy := { policy with edges := (source, policy.gotoLabel source name, target) :: policy.edges }
    policy := { policy with rows := (source, ⟨direct, terminalAction row.default, gotos⟩) :: policy.rows }
  return policy

end Silmaril.Formats.Lemon.Semantics
