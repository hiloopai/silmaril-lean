module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Bounded.Observed.Projection.Model.Defs
public import Silmaril.Cerberus.Bmc.WitnessSmt.Thms

import Silmaril.Proofs.Compiler.Core.GlobalBranch.ObservedModel

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Bounded.Observed.Projection.Model

open Preexec PreexecCat WitnessSmt

/-- Inversion returns the unique vertex of the observed constructor, and
checks that this vertex is an active write. No coherence premise. -/
theorem selected {n d : Nat} (rs : Fin n → Source) (i : Fin n)
    (hr : (rs i).reading = true) (h : resolves rs d i = true) :
    SelectedEvent rs d i ((choices rs).rf i) :=
  Proofs.selected rs i hr h

open Generic Core.Dynamics Silmaril.Compiler.Core.Verified.GlobalReader

variable {p : TypedProfile.FileProjection} {fuel : Nat} {q : Selected p fuel}
  {file : Program} {seed : Mem.Concrete.State} {base : Env} {slot : Initializer.SlotRun p.global file seed base}
  {a : Ranked.Projection q slot} {l : LocationInput p} {tid : Nat}
  {g : Generic.Checked a l tid} {u : Skeleton.Upstream} {es : List Skeleton.Emission}
  {k : Receipt.Static g u es} {x : Cut} {session : String} {m : Sample} (h : Decoded k x session m)

/-- Every active PNVI readout names the same allocation and all four
bytes at offset zero. This is independent of the Raw Core slot address. -/
theorem footprint (i : Vertex (preexec a l tid)) (c : Cell) (hc : (h.rows i).cell = some c) :
    c.prov = m.allocation.id ∧ c.offset = 0 ∧ c.index = m.allocation.base ∧
    c.base = m.allocation.base ∧ c.last = m.allocation.base + 3 ∧
    c.last < m.allocation.base + m.allocation.bytes :=
  Proofs.footprint h i c hc

/-- The independently built location matrix satisfies the pinned ordered
equations on each pair of observed active spans. The recorded cell contains
that bit and the RF bit calculated from the inverted selector. -/
theorem equations (i j : Vertex (preexec a l tid)) (c d : Cell)
    (hc : (h.rows i).cell = some c) (hd : (h.rows j).cell = some d) :
    SameLoc.Equations (g.inventory.locKind i) (g.inventory.locKind j) c.span d.span (g.loc i j) ∧
    (⟨((h.rows i).aid,(h.rows j).aid),g.loc i j,
      (g.inventory.locKind j).isRead && ((choices h.rows).rf j == i)⟩ : Pair) ∈ m.pairs :=
  Proofs.equations h i j c d hc hd

/-- The same inverted selectors and all sampled clocks give a satisfying
Lean witness. Ordered-slot coherence forces the two sources. -/
theorem witness :
    g.script.Holds (encode (choices h.rows)) ∧
    WitnessSmt.decode _ (encode_inRange (choices h.rows)) = choices h.rows ∧
    (choices h.rows).rf (g.rankVertex a.guardRank) = g.rankVertex a.guardSource ∧
    (choices h.rows).rf (g.rankVertex a.resultRank) = g.rankVertex a.armRank :=
  Proofs.witness h

/-- The actual rf_inv applications in the table resolve to those two
ranked writers under the typed site bijection. -/
theorem endpoints :
    SelectedEvent h.rows m.inverse (g.rankVertex a.guardRank) (g.rankVertex a.guardSource) ∧
    SelectedEvent h.rows m.inverse (g.rankVertex a.resultRank) (g.rankVertex a.armRank) :=
  Proofs.endpoints h

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Bounded.Observed.Projection.Model
