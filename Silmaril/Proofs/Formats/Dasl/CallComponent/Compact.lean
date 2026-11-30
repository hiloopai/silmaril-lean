module

public import Silmaril.Formats.Dasl.CallComponent.Compact.Defs
public import Silmaril.Semantics.CallComponent.Compact.Thms
public import Silmaril.Formats.Dasl.Wire.Canonical.Thms

public section

namespace Silmaril.Proofs.Formats.Dasl.CallComponent

open Silmaril.Formats.Dasl Silmaril.Formats.Dasl.CallComponent
open Silmaril.Semantics.CallComponent

private theorem projectKind_injective {a b : CallGraph.Kind} :
    projectKind a = projectKind b ↔ a = b := by
  cases a <;> cases b <;> decide

theorem projectGraph_admits_iff (g : CallGraph.CheckedGraph)
    (caller site : String) (kind : CallGraph.Kind) (target : String) :
    (projectGraph g).Admits ⟨⟨caller, site, projectKind kind⟩, target⟩ ↔
      ∃ row ∈ g.val.sites, row.caller = caller ∧ row.id = site ∧ row.kind = kind ∧
        (target ∈ row.targets ∨ row.mode = .open) := by
  simp only [Graph.Admits, projectGraph, List.mem_map, CallSite.Admits]
  constructor
  · rintro ⟨_, ⟨row, listed, rfl⟩, equal, admits⟩
    have h1 := congrArg Origin.caller equal
    have h2 := congrArg Origin.site equal
    have h3 := congrArg Origin.kind equal
    exact ⟨row, listed, h1, h2, projectKind_injective.mp h3, admits.imp_right beq_iff_eq.mp⟩
  · rintro ⟨row, listed, h1, h2, h3, admits⟩
    refine ⟨_, ⟨row, listed, rfl⟩, ?_, admits.imp_right beq_iff_eq.mpr⟩
    simp [h1, h2, h3]

theorem readCompact_spec {expected : String} {g : Graph String String String}
    {value ingress : Value} {d : Document} {i : IngressDocument} :
    readCompact expected g value ingress = some (d, i) ↔
      codec.decode? value = some d ∧ ingressCodec.decode? ingress = some i ∧
        d.graphId = expected ∧ i.graphId = d.graphId ∧ i.componentId = d.componentId ∧
        (CompactCut.mk d.component i.rows).Valid g := by
  unfold readCompact
  cases codec.decode? value with
  | none => simp
  | some doc =>
    cases ingressCodec.decode? ingress with
    | none => simp
    | some table =>
      change (if doc.graphId == expected && table.graphId == doc.graphId &&
          table.componentId == doc.componentId && (CompactCut.mk doc.component table.rows).check g
        then some (doc, table) else none) = some (d, i) ↔ _
      simp only [Bool.and_eq_true, beq_iff_eq, CompactCut.check_iff, Option.some.injEq]
      split
      · rename_i valid
        simp only [Bool.and_eq_true, beq_iff_eq, CompactCut.check_iff] at valid
        simp only [Option.some.injEq, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, rfl⟩
          exact ⟨rfl, rfl, valid.1.1.1, valid.1.1.2, valid.1.2, valid.2⟩
        · rintro ⟨rfl, rfl, _⟩
          exact ⟨rfl, rfl⟩
      · rename_i invalid
        simp only [Bool.and_eq_true, beq_iff_eq, CompactCut.check_iff] at invalid
        constructor
        · intro bad
          contradiction
        · rintro ⟨rfl, rfl, h1, h2, h3, h4⟩
          exfalso
          exact invalid ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩

theorem wireMatches_sound {value : Shallow Wire.Cid} {bytes : ByteArray}
    (checked : wireMatches value bytes = true) : Wire.parse? bytes = some value := by
  unfold wireMatches at checked
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, beq_iff_eq] at checked
  obtain ⟨⟨⟨bounded, links⟩, maps⟩, equal⟩ := checked
  rw [← equal]
  refine (Wire.canonical_roundtrip value ?_ bounded maps).2
  simp [links]

end Silmaril.Proofs.Formats.Dasl.CallComponent
