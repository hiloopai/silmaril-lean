module

public import Silmaril.Formats.Parser.Span.Defs

public section

namespace Silmaril.Proofs.Formats.Parser.Span

open Silmaril.Formats.Parser
open CategoryTheory

universe u

variable {S A B : Type u}

theorem support_ofRel (R : S → A → Prop) : ParseCST.support (ParseCST.ofRel R) = R := by
  funext s a
  apply propext
  constructor
  · rintro ⟨⟨⟨s', a'⟩, h⟩, rfl, rfl⟩
    exact h
  · intro h
    exact ⟨⟨(s, a), h⟩, rfl, rfl⟩

theorem hom_ofRel_ext {X : ParseCST S A} {R : S → A → Prop} (f g : X ⟶ ParseCST.ofRel R) :
    f = g := by
  apply ParseCST.hom_ext
  funext c
  apply Subtype.ext
  apply Prod.ext
  · exact (f.yield_map c).trans (g.yield_map c).symm
  · exact (f.ast_map c).trans (g.ast_map c).symm

theorem support_le_of_hom_ofRel {X : ParseCST S A} {R : S → A → Prop}
    (f : X ⟶ ParseCST.ofRel R) : ParseCST.support X ≤ R := by
  have h := ParseCST.support_mono f
  rwa [support_ofRel] at h

theorem nonempty_hom_iff_support_le {X Y : ParseCST S A} :
    Nonempty (X ⟶ Y) ↔ ParseCST.support X ≤ ParseCST.support Y := by
  constructor
  · rintro ⟨f⟩
    exact ParseCST.support_mono f
  · intro h
    have hc : ∀ c : X.Cst, ∃ d : Y.Cst, Y.yield d = X.yield c ∧ Y.ast d = X.ast c :=
      fun c => h _ _ ⟨c, rfl, rfl⟩
    choose m hy ha using hc
    exact ⟨⟨m, hy, ha⟩⟩

theorem support_id (A : Type u) : ParseCST.support (ParseCST.id A) = relId := by
  funext a a'
  apply propext
  constructor
  · rintro ⟨c, rfl, rfl⟩
    rfl
  · rintro rfl
    exact ⟨a, rfl, rfl⟩

theorem support_comp (X : ParseCST S A) (Y : ParseCST A B) :
    ParseCST.support (ParseCST.comp X Y) = relComp (ParseCST.support X) (ParseCST.support Y) := by
  funext s b
  apply propext
  constructor
  · rintro ⟨⟨⟨x, y⟩, h⟩, rfl, rfl⟩
    exact ⟨X.ast x, ⟨x, rfl, rfl⟩, ⟨y, h.symm, rfl⟩⟩
  · rintro ⟨a, ⟨x, rfl, rfl⟩, ⟨y, hy, rfl⟩⟩
    exact ⟨⟨(x, y), hy.symm⟩, rfl, rfl⟩

/-- One witness for the unique parse. -/
def oneWitness : ParseCST PUnit.{u + 1} PUnit.{u + 1} := ⟨PUnit, fun _ => ⟨⟩, fun _ => ⟨⟩⟩

/-- Two witnesses for the unique parse. -/
def twoWitnesses : ParseCST PUnit.{u + 1} PUnit.{u + 1} :=
  ⟨ULift Bool, fun _ => ⟨⟩, fun _ => ⟨⟩⟩

theorem multiplicity_forgotten :
    ∃ X Y : ParseCST PUnit.{u + 1} PUnit.{u + 1},
      ParseCST.support X = ParseCST.support Y ∧ ¬ Nonempty (X ≅ Y) := by
  refine ⟨oneWitness, twoWitnesses, ?_, ?_⟩
  · funext s a
    exact propext ⟨fun _ => ⟨⟨true⟩, rfl, rfl⟩, fun _ => ⟨⟨⟩, rfl, rfl⟩⟩
  · rintro ⟨e⟩
    have h : (⟨true⟩ : ULift Bool) = ⟨false⟩ := by
      have ht := congrFun (congrArg ParseCST.Hom.map e.inv_hom_id) ⟨true⟩
      have hf := congrFun (congrArg ParseCST.Hom.map e.inv_hom_id) ⟨false⟩
      exact ht.symm.trans hf
    cases h

theorem isoClass_support_mk (X : ParseCST S A) :
    ParseCST.IsoClass.support ⟦X⟧ = ParseCST.support X := rfl

theorem spanClass_support_id (X : SpanClass.{u}) :
    ParseCST.IsoClass.support (𝟙 X) = relId :=
  support_id X.carrier

theorem spanClass_support_comp {X Y Z : SpanClass.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ParseCST.IsoClass.support (f ≫ g) =
      relComp (ParseCST.IsoClass.support f) (ParseCST.IsoClass.support g) := by
  induction f using Quotient.inductionOn
  induction g using Quotient.inductionOn
  exact support_comp _ _

theorem isoClass_support_not_injective :
    ¬ Function.Injective
      (ParseCST.IsoClass.support : ParseCST.IsoClass PUnit.{u + 1} PUnit.{u + 1} → _) := by
  intro hinj
  obtain ⟨X, Y, hs, hiso⟩ := multiplicity_forgotten.{u}
  exact hiso (Quotient.exact (hinj (a₁ := ⟦X⟧) (a₂ := ⟦Y⟧) hs))

end Silmaril.Proofs.Formats.Parser.Span
