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

/-- The observed spans, Event constructors, installed equation and projected
application for one ordered pair. All term indices are capture-local. -/
structure ReadWriteCellAgreement (e : Projected.Execution) (m : MemoryAssertions.Capture)
    (c : SameLocation.Capture) (readId writeId : Nat) (localBit : Bool) (entry : SameLocation.Entry) where
  readSource : Projected.Source
  writeSource : Projected.Source
  memoryRead : MemoryAssertions.Row
  memoryWrite : MemoryAssertions.Row
  readSource_eq : e.source readId = some readSource
  writeSource_eq : e.source writeId = some writeSource
  memoryRead_eq : m.rows.find? (·.aid == readId) = some memoryRead
  memoryWrite_eq : m.rows.find? (·.aid == writeId) = some memoryWrite
  readRole : readSource.read = true ∧ memoryRead.read = true
  writeRole : writeSource.read = false ∧ memoryWrite.read = false
  readEvent : Projected.Wire.termsSame e.ast m 8 readSource.event memoryRead.event = true
  writeEvent : Projected.Wire.termsSame e.ast m 8 writeSource.event memoryWrite.event = true
  readSpan : Int × Int
  writeSpan : Int × Int
  readSpan_eq : observedSpan e readId = some readSpan
  writeSpan_eq : observedSpan e writeId = some writeSpan
  orderedEntry : c.entries.find? (fun x => x.ends == (readId, writeId)) = some entry
  equation : SameLocation.formula c.ast 8 entry.term =
    some (.equal (.loc readId writeId) (SameLocation.inside readId writeId))
  lhs : Nat
  tail : Nat
  equationArgs : ∃ decl, c.ast.app entry.term = some (decl, [lhs, tail])
  relation : Projected.Relation
  cell : Projected.Cell
  relation_eq : e.relation "extra" (TypedBranch.GuardBinding.Semantics.Decision.wireName "same_loc") = some relation
  orderedCell : relation.cells.find? (fun x => x.ends == (readId, writeId)) = some cell
  cellCheck : Projected.cellCheck e relation cell = true
  application : Projected.Wire.termsSame e.ast c.ast 8 cell.term lhs = true
  bit_eq : cell.bit = localBit
  footprint : decide (writeSpan.1 ≤ readSpan.1 ∧ readSpan.1 ≤ writeSpan.2) = localBit

/-- Run the one-cell check and retain its evidence. -/
def Sample.checkReadWriteCell {k : Static g u es} {pm : Projected.Capture} {r : Enumerator.Capture}
    {cat : CatSource.Capture} {deps : Dependencies.Capture} {n : Nat}
    (s : Sample k pm r cat deps n) {m : MemoryAssertions.Capture} {c : SameLocation.Capture}
    (_link : SameLocation.Linked m c) (read write : Vertex (preexec a l tid)) :
    Option { entry : SameLocation.Entry //
      ∃ ri wi, k.upstreamId read = some ri ∧ k.upstreamId write = some wi ∧
        Nonempty (ReadWriteCellAgreement s.execution m c ri wi (g.loc read write) entry) } := do
  let ⟨ri, hri⟩ ← (k.upstreamId read).attach
  let ⟨wi, hwi⟩ ← (k.upstreamId write).attach
  let e := s.execution
  let ⟨rs, hrs⟩ ← (e.source ri).attach
  let ⟨ws, hws⟩ ← (e.source wi).attach
  let ⟨mr, hmr⟩ ← (m.rows.find? (·.aid == ri)).attach
  let ⟨mw, hmw⟩ ← (m.rows.find? (·.aid == wi)).attach
  if pm.functionKey != m.functionKey then none else
  if hrole : (rs.read = true ∧ mr.read = true) ∧ (ws.read = false ∧ mw.read = false) then
    if hevent : Projected.Wire.termsSame e.ast m 8 rs.event mr.event = true ∧
        Projected.Wire.termsSame e.ast m 8 ws.event mw.event = true then do
      let ⟨rspan, hrspan⟩ ← (observedSpan e ri).attach
      let ⟨wspan, hwspan⟩ ← (observedSpan e wi).attach
      let ⟨entry, hentry⟩ ← (c.entries.find? (fun x => x.ends == (ri, wi))).attach
      let rhs := SameLocation.inside ri wi
      if heq : SameLocation.formula c.ast 8 entry.term = some (.equal (.loc ri wi) rhs) then do
        let ⟨(decl, [lhs, tail]), happ⟩ ← (c.ast.app entry.term).attach | none
        let ⟨rel, hrel⟩ ← (e.relation "extra" (TypedBranch.GuardBinding.Semantics.Decision.wireName "same_loc")).attach
        let ⟨cell, hcell⟩ ← (rel.cells.find? (fun x => x.ends == (ri, wi))).attach
        if ha : Projected.cellCheck e rel cell = true ∧
            Projected.Wire.termsSame e.ast c.ast 8 cell.term lhs = true then
          let bit := g.loc read write
          if hb : cell.bit = bit ∧ decide (wspan.1 ≤ rspan.1 ∧ rspan.1 ≤ wspan.2) = bit then
            some ⟨entry, ⟨ri, wi, hri, hwi, ⟨⟨rs, ws, mr, mw, hrs, hws, hmr, hmw, hrole.1,
              hrole.2, hevent.1, hevent.2, rspan, wspan, hrspan, hwspan, hentry, heq,
              lhs, tail, ⟨decl, happ⟩, rel, cell, hrel, hcell, ha.1, ha.2, hb.1, hb.2⟩⟩⟩⟩
          else none
        else none
      else none
    else none
  else none

/-- Check the exact ordered equation and its pre-block model readout. -/
@[expose] def Sample.readWriteCell {k : Static g u es} {pm : Projected.Capture} {r : Enumerator.Capture}
    {cat : CatSource.Capture} {deps : Dependencies.Capture} {n : Nat}
    (s : Sample k pm r cat deps n) {m : MemoryAssertions.Capture} {c : SameLocation.Capture}
    (link : SameLocation.Linked m c) (read write : Vertex (preexec a l tid)) :
    Option SameLocation.Entry := (s.checkReadWriteCell link read write).map Subtype.val

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.Receipt
