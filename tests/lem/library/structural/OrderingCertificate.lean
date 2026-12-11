module

public import OrderingInput
public import OrderingValues
public import Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Standard
import all Init.Data.String.Modify
meta import Lean.Util.CollectAxioms

/-! # The pinned source and its designated runtime, including negative assertions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.OrderingClient
open OrderingInput
open scoped Shallow
set_option maxRecDepth 131072
set_option maxHeartbeats 10000000

def sources := (fun {ss} (_ : Shallow.Parsed ss) => ss) parsed
theorem accepted : (Standard.linkFiles target parsed.val).toOption.isSome := by lem_rfl
attribute [local irreducible] Standard.linkSources Standard.linkFiles
def linked : Standard.Linked target sources := Shallow.Parsed.standard parsed target accepted
theorem replay : Standard.linkSources target sources = .ok linked :=
  Shallow.Parsed.standard_ok (t := target) (ss := sources) parsed accepted

attribute [local irreducible] linked
def client := (client? linked root).get (by lem_rfl)
attribute [local irreducible] client

theorem rules : linked.development.world.rules.isSome := by
  rw [linked.development.files.extension.rules_eq]; rfl

theorem comparator (δ : Core.TyEnv 4) :
    Sums.Equations client.L δ (linked.development.world.runtime _ client.z.sym δ) :=
  Sums.equations client.L δ rules client.z

private theorem scalar : payloads client = (tokens bad).map (OptionCompare.token client.L.order) := by lem_rfl
private theorem calls : linked.development.claims.map (·.run) = values client bad := by lem_rfl
theorem labels : linked.development.claims.map (·.key) = names := by lem_rfl
theorem results : linked.development.claims.map (·.run) = expected bad :=
  calls.trans (checked client bad rules scalar)

run_elab do
  for thm in [``replay, ``comparator, ``labels, ``results] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {thm}"

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.OrderingClient
