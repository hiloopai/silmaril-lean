module

public import Silmaril.Semantics.GraphFootprint.Defs
import Mathlib.Data.List.Nodup

public section
namespace Silmaril.Semantics.GraphFootprint.Proofs

open Footprint (Rows Resolution)

section

variable {Member Definition Requirement Export Wire Resource : Type*}
local notation "View" => Rows Member Definition Requirement Export Wire Resource
variable [DecidableEq Member] [DecidableEq Definition] [DecidableEq Requirement]
  [DecidableEq Export] [DecidableEq Wire] [DecidableEq Resource]
variable {ports : Ports Definition Requirement Export Wire} {valid : Rows Member Definition Requirement Export Wire Resource → Prop}
  {left right : Rows Member Definition Requirement Export Wire Resource}

theorem consumed_iff (w : Witness ports valid left right) {port : Requirement}
    (listed : port ∈ w.joined.view.requirements) :
    ports.consumed w.bindings port = true ↔ ∃ b ∈ w.bindings, b.1 = port := by
  simp only [Ports.consumed, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨b, hb, name⟩
    have required : b.1 ∈ w.joined.view.requirements :=
      Rows.mem_mergeRows.mpr (.inl (w.selects b hb).1)
    exact ⟨b, hb, List.inj_on_of_nodup_map w.names required listed name⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨b, hb, rfl⟩

theorem remaining_iff (w : Witness ports valid left right) (port : Requirement) :
    port ∈ w.output.requirements ↔
      (port ∈ left.requirements ∨ port ∈ right.requirements) ∧
        (∀ b ∈ w.bindings, b.1 ≠ port) := by
  change port ∈ w.joined.view.requirements.filter _ ↔ _
  rw [List.mem_filter]
  constructor
  · rintro ⟨listed, keep⟩
    refine ⟨Rows.mem_mergeRows.mp listed, fun b hb eq => ?_⟩
    simp [(consumed_iff w listed).mpr ⟨b, hb, eq⟩] at keep
  · rintro ⟨listed, keep⟩
    have joined : port ∈ w.joined.view.requirements := Rows.mem_mergeRows.mpr listed
    refine ⟨joined, ?_⟩
    cases used : ports.consumed w.bindings port with
    | false => rfl
    | true =>
      obtain ⟨b, hb, eq⟩ := (consumed_iff w joined).mp used
      exact (keep b hb eq).elim

theorem export_iff (w : Witness ports valid left right) (port : Export) :
    port ∈ w.output.exports ↔
      (port ∈ left.exports ∨ port ∈ right.exports) ∧
        (ports.hideExport w.output.requirements port = true →
          ∀ b ∈ w.bindings, b.2 ≠ port) := by
  change port ∈ (left.merge right).exports.filter _ ↔ _
  cases hide : ports.hideExport (ports.remaining w.joined.view w.bindings) port <;>
    simp [Rows.merge, Rows.mem_mergeRows, Witness.output, Ports.apply, hide]

theorem wire_iff (w : Witness ports valid left right) (edge : Wire) :
    edge ∈ w.output.wires ↔
      (edge ∈ left.wires ∨ edge ∈ right.wires) ∨ ∃ b ∈ w.bindings, edge ∈ ports.edges b := by
  change edge ∈ Rows.mergeRows left.wires right.wires ++ w.bindings.flatMap ports.edges ↔ _
  simp only [List.mem_append, Rows.mem_mergeRows, List.mem_flatMap]

end

theorem cfg_linked_successor_iff {Label Resource : Type*} [DecidableEq Label] [DecidableEq Resource]
    {left right : CFG.Topology Label Resource} (w : Witness CFG.ports CFG.Valid left right)
    (root src dst : Label) :
    dst ∈ (CFG.flat w.output root).successors src ↔
      ((src, dst) ∈ left.wires ∨ (src, dst) ∈ right.wires) ∨
        (∃ b ∈ w.bindings, src ∈ b.1.sources ∧ b.2.label = dst) ∨
        (∃ p ∈ w.output.requirements, src ∈ p.sources ∧ p.label = dst) := by
  change ((src, dst) ∈ w.output.wires ∨ _) ↔ _
  rw [wire_iff]
  simp [CFG.ports, or_assoc]

theorem call_potential_iff {Node Site Kind : Type} {Resource : Type*}
    [DecidableEq Node] [DecidableEq Site] (g : CallGraph.Topology Node Site Resource)
    (kind : Node × Site → Kind) (src dst : Node) :
    (CallGraph.graph g kind).Potential src dst ↔
      src ∈ g.members ∧ dst ∈ g.members ∧
        (CallGraph.installed g src dst ∨ ∃ i ∈ g.requirements,
          i.fromSite.1 = src ∧ (i.target = some dst ∨ i.target = none)) := by
  let sites := (g.wires.map Prod.fst ++ g.requirements.map CallComponent.Import.fromSite).dedup
  constructor
  · rintro ⟨srcMem, dstMem, row, rowMem, caller, admits⟩
    obtain ⟨site, _, rfl⟩ := List.mem_map.mp rowMem
    change site.1 = src at caller
    simp only [CallComponent.CallSite.Admits, List.mem_append, List.mem_map, List.mem_filterMap,
      List.mem_filter, decide_eq_true_eq, List.any_eq_true, Option.isNone_iff_eq_none] at admits
    refine ⟨srcMem, dstMem, ?_⟩
    rcases admits with (⟨wire, ⟨listed, key⟩, target⟩ | ⟨i, ⟨listed, key⟩, target⟩) |
        ⟨i, ⟨listed, key⟩, target⟩
    · exact .inl ⟨site.2, by rwa [← caller, ← key, ← target]⟩
    · exact .inr ⟨i, listed, (congrArg Prod.fst key).trans caller, .inl target⟩
    · exact .inr ⟨i, listed, (congrArg Prod.fst key).trans caller, .inr target⟩
  · rintro ⟨srcMem, dstMem, ⟨site, listed⟩ | ⟨i, listed, caller, target⟩⟩
    · have key : (src, site) ∈ sites := List.mem_dedup.mpr
        (List.mem_append_left _ (List.mem_map_of_mem listed))
      refine ⟨srcMem, dstMem, _, List.mem_map_of_mem key, rfl, ?_⟩
      exact .inl (List.mem_append_left _ (List.mem_map.mpr
        ⟨_, List.mem_filter.mpr ⟨listed, decide_eq_true rfl⟩, rfl⟩))
    · have key : i.fromSite ∈ sites := List.mem_dedup.mpr
        (List.mem_append_right _ (List.mem_map_of_mem listed))
      have atSite : i ∈ g.requirements.filter (fun p => decide (p.fromSite = i.fromSite)) :=
        List.mem_filter.mpr ⟨listed, decide_eq_true rfl⟩
      refine ⟨srcMem, dstMem, _, List.mem_map_of_mem key, caller, ?_⟩
      rcases target with exactTarget | openTarget
      · exact .inl (List.mem_append_right _ (List.mem_filterMap.mpr ⟨i, atSite, exactTarget⟩))
      · exact .inr (List.any_eq_true.mpr ⟨i, atSite, Option.isNone_iff_eq_none.mpr openTarget⟩)

end Silmaril.Semantics.GraphFootprint.Proofs
