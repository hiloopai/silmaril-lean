module

public import OrderingCertificate
public import OrderingReadback
import all Silmaril.Logic.Lem.Shallow.Standard
import all Init.Data.String.Modify
meta import Lean.Util.CollectAxioms

/-! # Match each exported proposition, in order, before interpreting any globals -/

public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.OrderingClient
open OrderingInput
open scoped Shallow
set_option maxRecDepth 131072
set_option maxHeartbeats 10000000
attribute [local irreducible] linked client

theorem length_eq : linked.development.claims.length = fields.length :=
  (List.length_map ..).symm.trans ((congrArg List.length labels).trans (by lem_rfl))

theorem matched :
    (linked.development.claims.zip fields).all (fun (c, xs) => (comparison linked root c xs).isSome) := by lem_rfl

theorem observed (c : Elaboration.Claim linked.development.world) (xs : Fields)
    (mem : (c, xs) ∈ linked.development.claims.zip fields)
    (K : @Core.Model linked.development.world.types linked.development.world.frag)
    (same : ∀ r ∈ Lem.ToHOL.refs c.term, laws client.L client.z K r) :
    (table linked root c).truth? K xs = some c.run :=
  nativeValue linked root c xs (List.all_eq_true.mp matched _ mem) client.L client.z K same

-- Swap the first two sum parameters in the last, heterogeneous comparator.
private def swap (xs : Fields) :=
  let n := xs.idxOf "sum"
  xs.take n ++ ["sum", "bool", "arr", "bool", "bool"] ++ xs.drop (n + 5)

private theorem swapped :
    ((linked.development.claims.zip fields)[13]?).map (fun (c, xs) =>
      (comparison linked root c (swap xs)).isSome) = some false := by lem_rfl

run_elab do
  for thm in [``length_eq, ``matched, ``observed, ``swapped] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {thm}"

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.OrderingClient
