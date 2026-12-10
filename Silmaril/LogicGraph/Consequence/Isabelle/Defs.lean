module

public import Silmaril.LogicGraph.Consequence.Isabelle.Catalogue.Defs
public import Silmaril.Logic.Lem.ToIsabelle.Thms

@[expose] public section

/-! # Isabelle/HOL and the family of linked Lem judgments

The component institution ranges over HOL signatures. The induced
institution ranges over Lem fragments. A fixed linkage specializes
component consequence and need not reflect it. -/

namespace Silmaril.LogicGraph.Consequence.Isabelle

open Silmaril.Logic.Lem Silmaril.Consequence Silmaril.Project.Shapes.Consequence
open Silmaril.Logic.Institution.Metatheory (HolSig)

universe u

abbrev room (S : HolSig) := (Logic.Isabelle.rooms.{u} Logic.Isabelle.HOL.axioms).obj S

theorem expansive : Logic.Isabelle.HOL.fromHOL.{u}.ModelExpansive :=
  Logic.Isabelle.HOL.modelExpansive

silmaril institution logic.isabelle.pure.institution := Silmaril.Logic.Isabelle.pure
  (title := "Pure fragment with an unconstrained Boolean judgment")
silmaril institution logic.isabelle.hol.institution := Silmaril.Logic.Isabelle.HOL.inst
  (hets := "Isabelle") (hets_relation := fragment)
  (title := "Pure with four Isabelle/HOL rule schemas over standard object models")
silmaril comorphism logic.isabelle.hol.from_pure := Silmaril.Logic.Isabelle.HOL.fromPure
  (title := "Adjoin the four rule schemas and restrict their models to Pure")
silmaril room logic.isabelle.hol.room := room
  (institution := "logic.isabelle.hol.institution")
silmaril comorphism logic.isabelle.hol.from_hol := Silmaril.Logic.Isabelle.HOL.fromHOL
  (from := "logic.institution.metatheory.hol.institution")
  (facts := [expansive])
  (title := "Translate HOL sequents to implications between Trueprop judgments")
silmaril corridor logic.isabelle.hol.sequent := Silmaril.Logic.Isabelle.HOL.sequentCorridor
  (facts := [Silmaril.Logic.Isabelle.HOL.modelExpansive])

/-- The extra supported HOL schemas already hold in the four-rule models. -/
abbrev nativeRules := Logic.Isabelle.family.{u}.map (CategoryTheory.homOfLE Logic.Isabelle.HOL.Native.includes)

silmaril comorphism logic.isabelle.hol.to_rules := nativeRules
  (from := "logic.isabelle.hol.institution") («to» := "logic.isabelle.hol.rules")
  (title := "Adjoin the supported HOL.thy rules without changing the admitted models")

abbrev inducedInstitution := ToIsabelle.family.institution
abbrev inducedRoom (F : Core.Fragment) := ToIsabelle.family.plain.room F

silmaril institution logic.lem.to_isabelle.induced := inducedInstitution
  (title := "Pure judgments in Isabelle/HOL models induced by Lem interpretations")
silmaril room logic.lem.to_isabelle.room := inducedRoom
  (institution := "logic.lem.to_isabelle.induced")
silmaril institution logic.lem.to_isabelle.native := Silmaril.Logic.Lem.ToIsabelle.institution
  (title := "The induced Isabelle/HOL family presented by frames and native tables")
silmaril comorphism logic.lem.to_isabelle.from_hol := Silmaril.Logic.Lem.ToIsabelle.fromHOL
  (facts := [Silmaril.Logic.Lem.ToIsabelle.fromHOL_expansive])
  (title := "Apply the HOL sequent bridge at each linked specialization")
silmaril comorphism logic.lem.to_isabelle.via_hol := Silmaril.Logic.Lem.ToIsabelle.viaHOL
  (facts := [Silmaril.Logic.Lem.ToIsabelle.viaHOL_expansive])
  (title := "Lower Lem through the HOL sequent family")
silmaril comorphism logic.lem.to_isabelle.lower := Silmaril.Logic.Lem.ToIsabelle.lower
  (facts := [Silmaril.Logic.Lem.ToIsabelle.lower_expansive])
  (title := "Close the Lem context with explicit Pure quantifiers")
silmaril comorphism logic.lem.to_isabelle.presentation := Silmaril.Logic.Lem.ToIsabelle.nativePresentation
  (facts := [Silmaril.Logic.Lem.ToIsabelle.nativePresentation_expansive])
silmaril comorphism logic.lem.to_isabelle.native_lower := Silmaril.Logic.Lem.ToIsabelle.comorphism
  (facts := [Silmaril.Logic.Lem.ToIsabelle.modelExpansive])

open ToHOL.Examples (flags bind s₀ s₁)
open Logic.Isabelle.HOL (translate)

def standard := roomSeq (room.{0} Lem.signature)
def deduction := LogicalSystem.listSys (Logic.Isabelle.logic.{0} Logic.Isabelle.HOL.axioms) Lem.signature
def induced := roomSeq (inducedRoom flags)
def linked := ToIsabelle.family.atBinding (bind true)

silmaril consequence_system logic.consequence.isabelle.hol.standard := standard
  (room := "logic.isabelle.hol.room")
  (room_at := "Silmaril.LogicGraph.Consequence.Lem.signature") (reading := "semantic")
  (title := "Isabelle/HOL fragment consequence over two Boolean constants")
silmaril consequence_system logic.consequence.isabelle.hol.deduction := deduction
  (room := "logic.isabelle.hol.room")
  (room_at := "Silmaril.LogicGraph.Consequence.Lem.signature") (reading := "derivability")
  (title := "Pure deductions with the four schemas at the two-constant signature")
silmaril consequence_system logic.consequence.lem.isabelle.induced := induced
  (room := "logic.lem.to_isabelle.room")
  (room_at := "Silmaril.Logic.Lem.ToHOL.Examples.flags") (reading := "semantic")
  (title := "Isabelle/HOL consequence in coherent families for the Lem flag fragment")

silmaril instance logic.consequence.isabelle.hol.sound (expect := THM)
  (title := "Pure deductions with the four schemas are sound") :=
  silmaril.shapes.consequence.sound_at (S := deduction) (T := standard)
@[answers "logic.consequence.isabelle.hol.sound" thm]
theorem sound : ∀ Γ φ, SoundAt deduction standard Γ φ :=
  listSys_le_roomSeq (Logic.Isabelle.logic_sound Logic.Isabelle.HOL.axioms) _

silmaril instance logic.consequence.lem.isabelle.specializes (expect := THM)
  (title := "All-model Isabelle/HOL consequence holds under the common linkage") :=
  silmaril.shapes.consequence.translates_at
  (S := standard) (T := induced) (f := List.map linked) (g := linked)
@[answers "logic.consequence.lem.isabelle.specializes" thm]
theorem specializes : ∀ Γ φ, TranslatesAt standard induced (List.map linked) linked Γ φ :=
  (ToIsabelle.family.specialize (bind true)).sound

theorem linked_entails :
    (inducedRoom flags).Entails {linked (translate s₀)} (linked (translate s₁)) := by
  have h := ((ToIsabelle.fromHOL.ρ.app flags).entails_map_iff
    (ToIsabelle.fromHOL_expansive flags) _ _).mp ToHOL.Examples.induced_entails
  exact fun M hp => h M (by rintro _ ⟨_, rfl, rfl⟩; exact hp _ rfl)

theorem unrestricted_fails : ¬ (room.{0} Lem.signature).Entails {translate s₀} (translate s₁) :=
  fun h => ToHOL.Examples.unrestricted_fails ((Logic.Isabelle.HOL.entails_iff {s₀} s₁).mpr
    (fun M hp => h M (by rintro _ rfl; exact hp _ ⟨s₀, rfl, rfl⟩)))

silmaril instance logic.consequence.lem.isabelle.reflects (expect := CSA)
  (title := "Does linking both slots to one instance reflect all-model Isabelle/HOL consequence?") :=
  silmaril.shapes.consequence.reflects_at
  (S := standard) (T := induced) (f := List.map linked) (g := linked)
@[answers "logic.consequence.lem.isabelle.reflects" csa]
theorem fails_reflection : ∃ Γ φ, ¬ ReflectsAt standard induced (List.map linked) linked Γ φ :=
  ⟨[translate s₀], translate s₁, fun h => unrestricted_fails fun M hp =>
    h (fun N hn => linked_entails N (fun _ he => hn _ (List.mem_singleton.mpr he)))
      M (fun _ hm => hp _ (List.mem_singleton.mp hm))⟩

end Silmaril.LogicGraph.Consequence.Isabelle
