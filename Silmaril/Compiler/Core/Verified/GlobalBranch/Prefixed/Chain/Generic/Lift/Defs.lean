module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic

open Core Core.Dynamics Preexec PreexecCat WitnessSmt RankedReplay
open Silmaril.Compiler.Core.Verified.GlobalReader

variable {p : TypedProfile.FileProjection} {fuel : Nat} {q : Selected p fuel}
  {file : Program} {seed : Mem.Concrete.State} {base : Env} {slot : Initializer.SlotRun p.global file seed base}
  {a : Ranked.Projection q slot} {l : LocationInput p} {tid : Nat}

/-- The two specified read results must fit the evaluated model-side signed
bounds. The checked initializer already gives a positive common byte span. -/
structure ReadBounds (a : Ranked.Projection q slot) (l : LocationInput p) : Prop where
  guard : Branch.signed l.evaluated (valuation a).guard
  result : Branch.signed l.evaluated (valuation a).result

instance (a : Ranked.Projection q slot) (l : LocationInput p) : Decidable (ReadBounds a l) :=
  decidable_of_iff (Branch.signed l.evaluated (valuation a).guard ∧ Branch.signed l.evaluated (valuation a).result)
    ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.guard,h.result⟩⟩

def Checked.rankVertex (g : Checked a l tid) (r : Rank a.rows.length) : Vertex (preexec a l tid) :=
  g.inventory.vertex r.succ

/-- Keep the selector only at an active read. Create has clock zero; the
initializer and ordinary events have strictly increasing positive clocks in
static inventory order, including the inactive arm position. -/
def Checked.lift (g : Checked a l tid) (w : Choices (a.rows.length+1)) : Choices (ids (preexec a l tid)).length :=
  ⟨fun v => Fin.cases (g.inventory.vertex 0) (fun r =>
    if (a.fixed tid).active r && ((a.fixed tid).kind r).isRead then g.rankVertex (w.rf r) else g.rankVertex r)
    (v.cast g.inventory.width), fun v => v.val⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic
