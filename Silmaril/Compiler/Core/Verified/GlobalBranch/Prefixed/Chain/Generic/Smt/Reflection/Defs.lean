module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.Smt.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic

open Core Core.Dynamics Preexec WitnessSmt RankedReplay
open Silmaril.Compiler.Core.Verified.GlobalReader

variable {p : TypedProfile.FileProjection} {fuel : Nat} {q : Selected p fuel}
  {file : Program} {seed : Mem.Concrete.State} {base : Env} {slot : Initializer.SlotRun p.global file seed base}
  {a : Ranked.Projection q slot} {l : LocationInput p} {tid : Nat}

/-- Agreement only at active read sites. The model's remaining selectors and
all clock values are deliberately absent. Scalar slots were fixed before SMT
emission; these are facts about those slots, not extra SMT variables. -/
structure Checked.ActiveReadAgreement (g : Checked a l tid) (ρ : Silmaril.Logic.Smt.Model)
    (z : Choices (ids (preexec a l tid)).length) (w : Choices (a.rows.length+1)) : Prop where
  selector : ∀ r, (a.fixed tid).active r = true → ((a.fixed tid).kind r).isRead = true →
    z.rf (g.rankVertex r) = g.rankVertex (w.rf r)
  variableValue : ∀ r, (a.fixed tid).active r = true → ((a.fixed tid).kind r).isRead = true →
    ρ (name (g.rankVertex r).val) = .int (rankId (w.rf r))
  operands : ∀ r, (a.fixed tid).active r = true → ((a.fixed tid).kind r).isRead = true →
    let value := prefixValue a.carrier (a.fixed tid) r
    g.values.readResult (g.rankVertex r) = some value ∧
      g.values.storePayload (z.rf (g.rankVertex r)) = some value

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic
