module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.Receipt.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.SameLocation.Defs

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.Receipt

open Skeleton Core Core.Dynamics PreexecCat
open Silmaril.Compiler.Core.Verified.GlobalReader

variable {p : TypedProfile.FileProjection} {fuel : Nat} {q : Selected p fuel}
  {file : Program} {seed : Mem.Concrete.State} {base : Env} {slot : Initializer.SlotRun p.global file seed base}
  {a : Ranked.Projection q slot} {l : LocationInput p} {tid : Nat}
  {g : Checked a l tid} {u : Upstream} {es : List Emission}

/-- Check one read-to-write cell against both the exact installed equation and
its captured application bit in one checked pre-block model. On success retain
the ordered equation entry, not the capture-local Event term indices. -/
def Sample.readWriteCell {k : Static g u es} {pm : Projected.Capture} {r : Enumerator.Capture}
    {cat : CatSource.Capture} {deps : Dependencies.Capture} {n : Nat}
    (s : Sample k pm r cat deps n) {m : MemoryAssertions.Capture} {c : SameLocation.Capture}
    (_link : SameLocation.Linked m c) (read write : Vertex (preexec a l tid)) :
    Option SameLocation.Entry := do
  let ri ← k.upstreamId read
  let wi ← k.upstreamId write
  let e := s.execution
  let rs ← e.source ri
  let ws ← e.source wi
  let mr ← m.rows.find? (·.aid == ri)
  let mw ← m.rows.find? (·.aid == wi)
  if pm.functionKey != m.functionKey || !rs.read || ws.read || !mr.read || mw.read ||
      !Projected.Wire.termsSame e.ast m 8 rs.event mr.event ||
      !Projected.Wire.termsSame e.ast m 8 ws.event mw.event then none else
  let (rb, _) ← observedSpan e ri
  let (wb, wm) ← observedSpan e wi
  let cell ← c.entries.find? (fun x => x.ends == (ri, wi))
  let .equal (.loc x y) rhs ← SameLocation.formula c.ast 8 cell.term | none
  let (_, [lhs, _]) ← c.ast.app cell.term | none
  let relation ← e.relation "extra" (TypedBranch.GuardBinding.Semantics.Decision.wireName "same_loc")
  let observed ← relation.cells.find? (fun x => x.ends == (ri, wi))
  if (x,y) != (ri,wi) || !Projected.cellCheck e relation observed ||
      !Projected.Wire.termsSame e.ast c.ast 8 observed.term lhs then none else
  let bit := g.loc read write
  let v : SameLocation.Valuation := ⟨fun i => if i == ri then rb else wb, fun _ => wm, fun _ _ => bit⟩
  if rhs.eval v == bit && observed.bit == bit then some cell else none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.Receipt
