module

public import Silmaril.Logic.Isabelle.Logics.CTT.Sets
import Silmaril.Proofs.Logic.Isabelle.Logics.CTT.Soundness
import Silmaril.Proofs.Logic.Isabelle.Logics.CTT.Source

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.CTT

open CategoryTheory Institution

universe u

theorem presentation_ne_bot (w red : Bool) : presentation w red ≠ ⊥ :=
  Ground.rules_ne_bot sentence (Step.NF (w := w) (red := red) (Γ := []))

theorem derives_iff (w red : Bool) (H : List (Judgment w)) (j : Judgment w) :
    (system w red).derives H j ↔ proves w red H j :=
  Ground.derives_iff _ _ _ _

abbrev fromNative (w red : Bool) :
    Inst.CoHom (Ground.native.{u} (system w red)) (institution.{u} w red) :=
  Ground.fromNative _ _

theorem fromNative_expansive (w red : Bool) : (fromNative.{u} w red).ModelExpansive :=
  Ground.modelExpansive _ _

noncomputable def fragmentIso (w red : Bool) :
    Ground.native.{u} (system w red) ≅ Ground.fragment.{u} (system w red) (code w) :=
  Ground.fragmentIso _ _

theorem erase_proof {red : Bool} {H : List (Judgment true)} {j : Judgment true}
    (h : proves true red H j) : proves false red (H.map Judgment.erase) j.erase :=
  (derives_iff ..).1 ((erasure red).derives ((derives_iff ..).2 h))

/-- These statements concern *object* equality and membership. -/
theorem zero_one : proves false true [] (.eqelem [] .zero (.succ .zero) .nat) :=
  (derives_iff ..).1 Proofs.Logic.Isabelle.Logics.CTT.zero_one

theorem empty_inhabited : proves false true [] (.elem [] .zero .empty) :=
  (derives_iff ..).1 Proofs.Logic.Isabelle.Logics.CTT.empty_inhabited

/-- A concrete model of the source separates even nested type constructors. -/
theorem shape_sound (w red : Bool) : (system w red).LocallySound shapeSat :=
  Proofs.Logic.Isabelle.Logics.CTT.shape_sound w red

noncomputable def shapeModel (w red : Bool) :=
  Ground.expand.{u} (system w red) (code w) (Ground.theoryOf (shape_sound w red) ())

theorem shapeModel_iff (w red : Bool) (j : Judgment w) :
    ((rooms.{u} (presentation w red)).obj Ground.signature).Sat
      (shapeModel w red) (sentence j) ↔ shapeSat () j :=
  Ground.concrete_iff _ (shape_sound w red) () _

theorem nat_ne_empty : ¬ proves false true [] (.eqtype [] .nat .empty) := by
  intro h
  have e := (system false true).derives_soundFor (shape_sound false true) _ _
    ((derives_iff ..).2 h) () (by simp [Consequence.listSat])
  simp [Consequence.listSat, shapeSat, shape] at e

/-- The annotated system validates every primitive rule in sets, with
actual graph equality, even with trans_red enabled. -/
theorem sets_sound (red : Bool) : (system true red).LocallySound Sets.sat.{u} :=
  Proofs.Logic.Isabelle.Logics.CTT.sets_sound red

noncomputable def setModel (red : Bool) :=
  Ground.expand.{u} (system true red) (code true) (Ground.theoryOf (sets_sound.{u} red) ())

theorem setModel_iff (red : Bool) (j : Judgment true) :
    ((rooms.{u} (presentation true red)).obj Ground.signature).Sat
      (setModel red) (sentence j) ↔ Sets.sat.{u} () j :=
  Ground.concrete_iff _ (sets_sound red) () _

noncomputable def setFragmentIso (red : Bool) :
    Ground.concrete.{u} Sets.sat.{u} ≅
      Ground.concreteFragment.{u} (code true) (sets_sound.{u} red) :=
  Ground.concreteIso _ _

theorem valid_of_proves {red : Bool} {j : Judgment true} (h : proves true red [] j) :
    Sets.sat.{u} () j :=
  (system true red).derives_soundFor (sets_sound red) _ _ ((derives_iff ..).2 h) ()
    (by simp [Consequence.listSat])

theorem no_empty (red : Bool) (a : Term true) : ¬ proves true red [] (.elem [] a .empty) :=
  fun h => ZFSet.notMem_empty _ (valid_of_proves.{0} h (fun _ => ∅) trivial)

end Silmaril.Logic.Isabelle.Logics.CTT
