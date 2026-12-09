module

public import Silmaril.Cerberus.Bmc.PreexecSmt.Located.Defs
public import Silmaril.Cerberus.Bmc.PreexecSmt.Thms
public import Silmaril.Cerberus.Bmc.SameLoc.Thms

public section
namespace Silmaril.Cerberus.Bmc.PreexecSmt.Located.Proofs

open Preexec PreexecCat

variable {σ : Type} {p : Preexecution σ}

theorem metadata_eq_some_iff (event : Vertex p → ConcreteRC11.Event) (span : Vertex p → SameLoc.Span)
    (value : BaseWitness.ValueFacts (ids p).length) (m : Metadata p) :
    metadata event span value = some m ↔ m.event = event ∧ m.value = value ∧
      ∀ a b, SameLoc.Equations (event a).form.kind (event b).form.kind (span a) (span b) (m.sameLoc a b) := by
  obtain ⟨e, loc, val⟩ := m
  simp only [metadata, Option.map_eq_some_iff, Metadata.mk.injEq]
  constructor
  · rintro ⟨loc', hb, rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, (SameLoc.build_eq_some_iff _ _ _).mp hb⟩
  · rintro ⟨rfl, rfl, h⟩
    exact ⟨loc, (SameLoc.build_eq_some_iff _ _ _).mpr h, rfl, rfl, rfl⟩

theorem metadata_eq_none_iff (event : Vertex p → ConcreteRC11.Event) (span : Vertex p → SameLoc.Span)
    (value : BaseWitness.ValueFacts (ids p).length) :
    metadata event span value = none ↔ ∀ loc : Cat.Matrix (ids p).length,
      ¬ ∀ a b, SameLoc.Equations (event a).form.kind (event b).form.kind (span a) (span b) (loc a b) := by
  simp only [metadata, Option.map_eq_none_iff]
  constructor
  · intro h loc hl
    rw [(SameLoc.build_eq_some_iff _ _ _).mpr hl] at h
    exact absurd h (by simp)
  · intro h
    cases hb : SameLoc.build (fun a => (event a).form.kind) span with
    | none => rfl
    | some loc => exact absurd ((SameLoc.build_eq_some_iff _ _ _).mp hb) (h loc)

theorem checkWitness_candidate {event : Vertex p → ConcreteRC11.Event} {span : Vertex p → SameLoc.Span}
    {value : BaseWitness.ValueFacts (ids p).length} {m : Metadata p}
    (h : metadata event span value = some m) (w : WitnessSmt.Choices (ids p).length) :
    SameLoc.checkWitness (m.candidate w).witness span = true := by
  obtain ⟨he, -, hl⟩ := (metadata_eq_some_iff event span value m).mp h
  subst he
  exact (SameLoc.checkWitness_iff _ span).mpr hl

theorem checkWitness_fixed {event : Vertex p → ConcreteRC11.Event} {span : Vertex p → SameLoc.Span}
    {value : BaseWitness.ValueFacts (ids p).length} {m : Metadata p}
    (h : metadata event span value = some m) (v : σ) (w : WitnessSmt.Choices (ids p).length) :
    SameLoc.checkWitness ((m.fixed v).witness w) span = true :=
  checkWitness_candidate h w

theorem script_sat_iff {event : Vertex p → ConcreteRC11.Event} {span : Vertex p → SameLoc.Span}
    {value : BaseWitness.ValueFacts (ids p).length} {m : Metadata p}
    (h : metadata event span value = some m) (hp : m.checkPartition = true) (v : σ) (display : Bool) :
    (m.script v).Sat ↔ ∃ w r, ConcreteRC11.run p v (m.candidate w) display = .ok (.checked r) ∧
      r.consistent = true ∧ SameLoc.checkWitness (m.candidate w).witness span = true := by
  rw [PreexecSmt.script_sat_iff m v hp display]
  exact exists_congr fun w => exists_congr fun r => by
    simp only [checkWitness_candidate h w, and_true]

end Silmaril.Cerberus.Bmc.PreexecSmt.Located.Proofs
