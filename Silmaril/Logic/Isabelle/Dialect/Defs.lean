module

public import Silmaril.Logic.Institution.AxiomFamily.Labelled.Thms
public import Silmaril.Logic.Institution.Grothendieck.Logic.Thms
public import Silmaril.Logic.Institution.Hets.LogicGraph
public import Silmaril.Logic.Isabelle.Derivation.Translation.Thms

@[expose] public section

/-! # Isabelle/X with the dialect in the signature or the model

A dialect is a stable family of typed Pure axioms. The choice of index category
determines which changes of dialect are allowed. -/

namespace Silmaril.Logic.Isabelle.Dialect

open CategoryTheory Institution Derivation
open Institution.Metatheory (HolSig LogicalSystem)

universe u

/-- All compatible proof translations, including changes of syntax. -/
def translated : IndexedLogic Presented.{u} where
  Sign _ := HolSig
  component D := Isabelle.logic.{u} D.axioms
  map d := Presented.Hom.logicMap d
  map_id := Presented.toInstitutions.map_id
  map_comp := Presented.toInstitutions.map_comp

/-- Every source axiom is provable from the target axioms. -/
def deductive : IndexedLogic Deductive where
  Sign _ := HolSig
  component D := Isabelle.logic.{u} D.axioms
  map d := Included.coHom d.le
  map_id := deductiveFamily.map_id
  map_comp := deductiveFamily.map_comp

/-- The canonical diagram uses literal inclusion of declarations. -/
abbrev raw := deductive.{u}.reindex toDeductive

/-- The signature category does not depend on the standard model universe. -/
abbrev Signature := IndexedCoInst.FlatSig family.{0}

abbrev sig (A : Axioms) (S : HolSig) : Signature := ⟨A, S⟩

/-- The two components vary independently. -/
def extend {A B : Axioms} {S T : HolSig} (h : A ≤ B) (k : S ≤ T) :
    sig A S ⟶ sig B T := ⟨homOfLE h, (homOfLE k : S ⟶ T)⟩

/-- The same presentations, ordered by inclusion of derivable judgments. -/
abbrev deductiveSig (A : Axioms) (S : HolSig) : IndexedCoInst.FlatSig deductiveFamily.{0} :=
  ⟨⟨A⟩, S⟩

def includeDerived {A B : Axioms} {S T : HolSig} (h : Included A B) (k : S ≤ T) :
    deductiveSig A S ⟶ deductiveSig B T :=
  ⟨homOfLE h, (homOfLE k : S ⟶ T)⟩

/-- The Grothendieck logic with the actual Pure calculus in each room. -/
abbrev logic : LogicalSystem.{0, 0, 0, u + 1, u + 1} Signature := raw.{u}.flat

abbrev inst := logic.{u}.toInst

/-- Pure proof trees are independent of the model universe. -/
abbrev pi := logic.{0}.pi

/-- Embed a fixed Isabelle/X calculus and its models. -/
abbrev fixed (A : Axioms) : LogicalSystem.CoHom (Isabelle.logic.{u} A) logic.{u} :=
  raw.ι A

/-- A local Hets graph, with paths interpreted by the existing family functor. -/
abbrev graph := IndexedCoInst.toLogicGraph family.{u}

/-- Retain the same signatures and calculus when admitting more translations. -/
def toIncluded : LogicalSystem.CoHom logic.{u} deductive.{u}.flat :=
  deductive.pre toDeductive

def toTranslated : LogicalSystem.CoHom logic.{u} translated.{u}.flat :=
  translated.pre liftedFamily

/-- Here a signature is just a HolSig. A model selects an axiom family
and interprets its instances. Sentences can also require declarations. -/
abbrev modelInst := AxiomFamily.Labelled.inst Pure.inst.{u}

/-- The signature (A, S) becomes the theory at S presented by the requirement A. -/
abbrev encode : Inst.SimpleTheoroidalCoHom inst.{u} modelInst.{u} :=
  AxiomFamily.Labelled.fromTotal Pure.inst.{u}

/-- The ordinary premises together with a declaration requirement. -/
abbrev assuming (A : Axioms) {S : HolSig} (Γ : Set (Pure.Sentence S)) :
    Set (Pure.Sentence S ⊕ Axioms) :=
  AxiomFamily.Labelled.premises Pure.inst.{0} A Γ

end Silmaril.Logic.Isabelle.Dialect
