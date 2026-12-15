module

public import Silmaril.SSA.IndexedKrishnaswami.Signature
public import Silmaril.SSA.IndexedKrishnaswami.Retract
public import Silmaril.SSA.IndexedProducts.Institution
public import Silmaril.SSA.CalculusInstitution.Syntax

/-! # Indexed equation institutions for Neel Krishnaswami's calculi -/

@[expose] public section

namespace SSA.Indexed

open CategoryTheory Silmaril.Logic.Institution
open Silmaril.SSA.CalculusInstitution Silmaril.SSA.IndexedProducts

variable (d : Dialect)

def expressions (ε : Eff) : TermPresentation (direct ε) where
  Raw {S} j := Expr d S ε j.1 j.2
  split _ := Expr.split d

def controls : TermPresentation Silmaril.SSA.CalculusInstitution.labels where
  Raw {S} j := Control d S j.1 j.2.1 j.2.2
  split _ := Control.split d

def values : TermPresentation Enriched.values where
  Raw {S} j := Value d S j.1 j.2
  split _ := Value.split d

def computations : TermPresentation Enriched.computations where
  Raw {S} j := Comp d S j.1 j.2.1 j.2.2
  split _ := Comp.split d

universe m n z

variable {L : Language.{1,0,0} Sig} (P : TermPresentation L)
    (A : Semantics.{1,0,0,0,m,n,z} L)

/-- Keep raw ambient profiles. Links and the common local judgment are in
normal form. Local operands are quotiented only by identical expansion. -/
def institution : Signature d ⥤ Room :=
  expansion d ⋙ (P.semantics A).institution

/-- Natural on all profile maps, with inverse corridors on whole model categories. -/
def expansionIso :
    institution d P A ≅ (signatureEquivalence d).functor ⋙ A.institution :=
  (Profile.split d).reindexIso (P.iso A)

/-- Comparison in the opposite direction, along the chosen section on profiles. -/
def quotationIso :
    (signatureEquivalence d).inverse ⋙ institution d P A ≅ A.institution :=
  (reverseIso (signatureEquivalence d) (expansionIso d P A)).symm

/-- Change of dialect on raw signatures and normalized equations. -/
def changeDialect (e : Dialect) (Q : TermPresentation L) :
    institution d P A ≅
      ((signatureEquivalence d).trans (signatureEquivalence e).symm).functor ⋙ institution e Q A :=
  expansionIso d P A ≪≫ Functor.isoWhiskerLeft (expansion d) (quotationIso e Q A).symm ≪≫
    (Functor.associator _ _ _).symm

/-- Satisfaction of an imported equation compares the actual expanded operands
in the reduct, regardless of whether its vocabulary map identifies symbols. -/
theorem sat_expansion (S : Signature d) (T : Sig) (f : T ⟶ Profile.expand S)
    (j : L.Judgment T) (x y : P.Raw j) (M : (A.room (Profile.expand S)).Mod) :
    ((institution d P A).obj S).Sat M ⟨T, f, ⟨j, (P.split j).classOf x, (P.split j).classOf y⟩⟩ ↔
      A.eval ((A.reduct f).obj M) ((P.split j).expand x) =
        A.eval ((A.reduct f).obj M) ((P.split j).expand y) :=
  Iff.rfl

end SSA.Indexed
