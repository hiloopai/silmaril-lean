module

public import Silmaril.Logic.Isabelle.Institution.AxiomLattice.Comparison.Defs

@[expose] public section

/-! # Absorption, lattice operations and the institution functors -/

namespace Silmaril.Logic.Isabelle

open CategoryTheory Institution
open Institution.AxiomFamily (semanticClosure)

universe u

/-- With deductively closed theorem sets as models, semantic closure of a raw
presentation is the existing deductive closure operator. -/
theorem semanticClosure_syntacticRooms :
    AxiomFamily.semanticClosure Derivation.syntacticRooms = Derivation.closure :=
  ClosureOperator.ext _ _ fun A => Subfunctor.ext (funext (Derivation.syntactic_fiber A))

@[simp] theorem semanticClosure_deductiveClosure (A : Axioms) :
    semanticClosure Pure.inst.{u} (Derivation.closure A) = semanticClosure Pure.inst.{u} A :=
  le_antisymm (ClosureOperator.closure_min (deductiveClosure_le_semanticClosure A)
    ((semanticClosure Pure.inst.{u}).isClosed_closure A))
    ((semanticClosure Pure.inst.{u}).monotone (Derivation.closure.le_closure A))

@[simp] theorem deductiveClosure_semanticClosure (A : Axioms) :
    Derivation.closure (semanticClosure Pure.inst.{u} A) = semanticClosure Pure.inst.{u} A :=
  (deductivelyClosed_of_semanticallyClosed ((semanticClosure Pure.inst.{u}).isClosed_closure A)).closure_eq

/-- Adding all deductive theorems as axioms gives an invertible institutional arrow. -/
theorem deductiveClosure_isIso (A : Axioms) :
    IsIso (family.{u}.map (homOfLE (Derivation.closure.le_closure A))) :=
  AxiomFamily.isIso_comorphism Pure.inst.{u} _ (semanticClosure_deductiveClosure A).symm

namespace SemanticTheory

@[simp] theorem toDeductive_val (T : SemanticTheory.{u}) : (toDeductive T).val = T.val := rfl

@[simp] theorem ofDeductive_generated (A : Axioms) :
    ofDeductive.{u} (Derivation.generated A) = (semanticClosure Pure.inst.{u}).toCloseds A :=
  Subtype.ext (semanticClosure_deductiveClosure A)

@[simp] theorem ofDeductive_toDeductive (T : SemanticTheory.{u}) :
    ofDeductive (toDeductive T) = T :=
  gi.l_u_eq T

/-- The other round trip fixes exactly the deductive theories closed for the standard models. -/
theorem toDeductive_ofDeductive_eq_iff (T : Derivation.ClosedTheory) :
    toDeductive (ofDeductive.{u} T) = T ↔ (semanticClosure Pure.inst.{u}).IsClosed T.val :=
  Subtype.ext_iff.trans (semanticClosure Pure.inst.{u}).isClosed_iff.symm

theorem ofDeductive_iSup {ι : Sort*} (F : ι → Derivation.ClosedTheory) :
    ofDeductive.{u} (⨆ i, F i) = ⨆ i, ofDeductive.{u} (F i) := gi.gc.l_iSup

theorem toDeductive_iInf {ι : Sort*} (F : ι → SemanticTheory.{u}) :
    toDeductive (⨅ i, F i) = ⨅ i, toDeductive (F i) := gi.gc.u_iInf

/-- On closed semantic theories, only identities become invertible. -/
theorem isIso_map_iff {X Y : SemanticTheory.{u}} (f : X ⟶ Y) :
    IsIso (family.map f) ↔ X = Y := by
  have h := AxiomFamily.isIso_comorphism_iff Pure.inst.{u} (show X.val ≤ Y.val from f.le)
  rw [X.property.closure_eq, Y.property.closure_eq] at h
  exact h.trans Subtype.ext_iff.symm

/-- The two routes from raw presentations to standard semantic theories agree on arrows too. -/
theorem generation_eq :
    Derivation.toDeductive ⋙ deductiveGeneration ⋙ gi.{u}.gc.monotone_l.functor =
      (semanticClosure Pure.inst.{u}).gi.gc.monotone_l.functor :=
  CategoryTheory.Functor.ext ofDeductive_generated (fun _ _ _ => Subsingleton.elim _ _)

/-- Applying standard semantic closure on deductive theories retains their institutions. -/
noncomputable def closedFamilyIso :
    Derivation.closure.gi.gc.monotone_u.functor ⋙ Isabelle.family.{u} ≅
      gi.{u}.gc.monotone_l.functor ⋙ family.{u} :=
  Functor.isoWhiskerLeft Derivation.closure.gi.gc.monotone_u.functor
    (AxiomFamily.familyClosureIso Pure.inst.{u})

end SemanticTheory

/-- Passing from a deductive presentation to its closed representative is
invertible in the preorder of derivations on fixed syntax. -/
def deductiveGenerationIso :
    𝟭 Derivation.Deductive ≅ deductiveGeneration ⋙
      Derivation.closure.gi.gc.monotone_u.functor ⋙ Derivation.toDeductive :=
  NatIso.ofComponents (fun D =>
    { hom := homOfLE (Derivation.included_of_le (Derivation.closure.le_closure D.axioms))
      inv := homOfLE (Derivation.included_of_axioms le_rfl)
      hom_inv_id := Subsingleton.elim _ _
      inv_hom_id := Subsingleton.elim _ _ })
    (fun _ => Subsingleton.elim _ _)

/-- The institution functor on derivability inclusions factors through the
Galois insertion, up to natural isomorphism. -/
noncomputable def deductiveFamilyIso :
    Derivation.deductiveFamily.{u} ≅ deductiveGeneration ⋙
      SemanticTheory.gi.{u}.gc.monotone_l.functor ⋙ SemanticTheory.family.{u} :=
  Functor.isoWhiskerRight deductiveGenerationIso Derivation.deductiveFamily.{u} ≪≫
    Functor.isoWhiskerLeft deductiveGeneration SemanticTheory.closedFamilyIso.{u}

/-- The forward arrow is induced by ordinary axiom inclusion. -/
theorem deductiveFamilyIso_hom_app (X : Derivation.Deductive) :
    deductiveFamilyIso.{u}.hom.app X = family.{u}.map (homOfLE
      ((Derivation.closure.le_closure X.axioms).trans
        ((semanticClosure Pure.inst.{u}).le_closure (Derivation.closure X.axioms)))) :=
  (family.{u}.map_comp (homOfLE (Derivation.closure.le_closure X.axioms))
    (homOfLE ((semanticClosure Pure.inst.{u}).le_closure (Derivation.closure X.axioms)))).symm

/-- A derivability inclusion becomes invertible precisely when its semantic
images agree, even for presentations incomparable by raw inclusion. -/
theorem deductiveFamily_map_isIso_iff {X Y : Derivation.Deductive} (f : X ⟶ Y) :
    IsIso (Derivation.deductiveFamily.{u}.map f) ↔
      SemanticTheory.ofDeductive.{u} (Derivation.generated X.axioms) =
        SemanticTheory.ofDeductive.{u} (Derivation.generated Y.axioms) :=
  (NatIso.isIso_map_iff deductiveFamilyIso.{u} f).trans
    (SemanticTheory.isIso_map_iff ((deductiveGeneration ⋙ SemanticTheory.gi.{u}.gc.monotone_l.functor).map f))

end Silmaril.Logic.Isabelle
