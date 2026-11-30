module

public import Silmaril.Semantics.GraphFootprint.Defs
public import Silmaril.Semantics.Region.Tree.CFG.Thms
import Silmaril.Proofs.Semantics.GraphFootprint.Basic

public section
namespace Silmaril.Semantics.GraphFootprint

open Footprint (Rows ResolutionPolicy Resolution)
open Region.Tree (FlatCFG LabelCover SegCFG TreeRow)

section

variable {Member Definition Requirement Export Wire Resource : Type*}
local notation "View" => Rows Member Definition Requirement Export Wire Resource
variable [DecidableEq Member] [DecidableEq Definition] [DecidableEq Requirement]
  [DecidableEq Export] [DecidableEq Wire] [DecidableEq Resource]
variable {ports : Ports Definition Requirement Export Wire} {valid : Rows Member Definition Requirement Export Wire Resource → Prop}
  {left right : Rows Member Definition Requirement Export Wire Resource} {Role Phase : Type*}
  {policy : ResolutionPolicy String Role Phase (Binding Requirement Export)}
  {phase : Phase} {consumer provider : Role}

theorem Witness.resolution (w : Witness ports valid left right) {b : Binding Requirement Export}
    (selected : b ∈ w.bindings) (roles : policy.roles phase consumer provider)
    (permit : policy.permits phase consumer provider (ports.requirementKey b.1) b) :
    Resolution policy phase consumer provider (ports.keys left) (ports.keys right)
      (ports.requirementKey b.1) b :=
  let h := w.selects b selected
  ⟨⟨b.1, h.1, rfl⟩, ⟨b.2, h.2.1, h.2.2.1.symm⟩, roles, permit⟩

/-- Each installed binding carries a resolution at the abstract key
observation, with the same selected rows as its receipt. -/
theorem link_iff (out : View) :
    ((left, right), out) ∈ link ports valid policy phase consumer provider ↔
      ∃ w : Witness ports valid left right, out = w.output ∧
        ∀ b ∈ w.bindings, Resolution policy phase consumer provider (ports.keys left)
          (ports.keys right) (ports.requirementKey b.1) b :=
  ⟨fun ⟨w, checked, eq⟩ => ⟨w, eq, fun b hb => w.resolution hb (checked b hb).1 (checked b hb).2⟩,
   fun ⟨w, eq, checked⟩ => ⟨w, fun b hb => ⟨(checked b hb).roles, (checked b hb).permitted⟩, eq⟩⟩

theorem Witness.consumed_iff (w : Witness ports valid left right) {port : Requirement}
    (listed : port ∈ w.joined.view.requirements) :
    ports.consumed w.bindings port = true ↔ ∃ b ∈ w.bindings, b.1 = port :=
  Proofs.consumed_iff w listed

theorem Witness.remaining_iff (w : Witness ports valid left right) (port : Requirement) :
    port ∈ w.output.requirements ↔
      (port ∈ left.requirements ∨ port ∈ right.requirements) ∧
        (∀ b ∈ w.bindings, b.1 ≠ port) :=
  Proofs.remaining_iff w port

theorem Witness.export_iff (w : Witness ports valid left right) (port : Export) :
    port ∈ w.output.exports ↔
      (port ∈ left.exports ∨ port ∈ right.exports) ∧
        (ports.hideExport w.output.requirements port = true →
          ∀ b ∈ w.bindings, b.2 ≠ port) :=
  Proofs.export_iff w port

theorem Witness.wire_iff (w : Witness ports valid left right) (edge : Wire) :
    edge ∈ w.output.wires ↔
      (edge ∈ left.wires ∨ edge ∈ right.wires) ∨ ∃ b ∈ w.bindings, edge ∈ ports.edges b :=
  Proofs.wire_iff w edge

end

/-- Successors of a linked CFG come from the old wires, the selected exit
sources redirected to their entry labels, and the residual exits. -/
theorem CFG.linked_successor_iff {Label Resource : Type*} [DecidableEq Label] [DecidableEq Resource]
    {left right : CFG.Topology Label Resource} (w : Witness CFG.ports CFG.Valid left right)
    (root src dst : Label) :
    dst ∈ (CFG.flat w.output root).successors src ↔
      ((src, dst) ∈ left.wires ∨ (src, dst) ∈ right.wires) ∨
        (∃ b ∈ w.bindings, src ∈ b.1.sources ∧ b.2.label = dst) ∨
        (∃ p ∈ w.output.requirements, src ∈ p.sources ∧ p.label = dst) :=
  Proofs.cfg_linked_successor_iff w root src dst

/-- The installed call edges at a caller-local site are exactly the old
wires and the selected imports bound at that site. -/
theorem CallGraph.linked_wire_iff {Node Site : Type} {Resource : Type*}
    [DecidableEq Node] [DecidableEq Site] [DecidableEq Resource]
    {requirementKey : CallComponent.Import Node Site → String}
    {exportKey : CallComponent.Entry Node Site → String}
    {left right : CallGraph.Topology Node Site Resource}
    (w : Witness (CallGraph.ports requirementKey exportKey) CallGraph.Valid left right)
    (site : Node × Site) (dst : Node) :
    (site, dst) ∈ w.output.wires ↔ (site, dst) ∈ left.wires ∨ (site, dst) ∈ right.wires ∨
      ∃ b ∈ w.bindings, b.1.fromSite = site ∧ b.2.target = dst := by
  simpa [CallGraph.ports, or_assoc, eq_comm] using w.wire_iff (site, dst)

/-- Potential adjacency between members comes from an installed wire, an
import naming the target, or an open import at the caller. -/
theorem CallGraph.potential_iff {Node Site Kind : Type} {Resource : Type*}
    [DecidableEq Node] [DecidableEq Site] (g : CallGraph.Topology Node Site Resource)
    (kind : Node × Site → Kind) (src dst : Node) :
    (CallGraph.graph g kind).Potential src dst ↔
      src ∈ g.members ∧ dst ∈ g.members ∧
        (CallGraph.installed g src dst ∨ ∃ i ∈ g.requirements,
          i.fromSite.1 = src ∧ (i.target = some dst ∨ i.target = none)) :=
  Proofs.call_potential_iff g kind src dst

theorem CFG.flat_sourceClosed {Label Resource : Type*} {g : CFG.Topology Label Resource}
    (h : CFG.Valid g) (root : Label) : (CFG.flat g root).SourceClosed :=
  fun _ _ edge => edge.elim (fun wire => (h.2.2.2.2.1 _ wire).1)
    (fun ⟨port, listed, source, _⟩ => (h.2.2.2.2.2.1 port listed).2 _ source)

/-- Recheck the local cover on the graph at the chosen root. -/
theorem CFG.flatten_lift {Label Resource V Seg : Type*} (g : CFG.Topology Label Resource)
    (root : Label) (tree : TreeRow V Seg Label) (cover : LabelCover tree (CFG.flat g root)) :
    (SegCFG.lift tree (CFG.flat g root)).flatten = CFG.flat g root :=
  Region.Tree.flatten_lift _ _ cover

end Silmaril.Semantics.GraphFootprint
