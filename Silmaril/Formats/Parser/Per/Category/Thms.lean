module

public import Silmaril.Formats.Parser.Per.Category.Defs
import Silmaril.Proofs.Formats.Parser.Per.Category

@[expose] public section

/-!
# Compatibility of parser PERs with the existing PER category

Statements for `Silmaril.Formats.Parser.Per.Category.Defs`; long proofs are in
`Silmaril.Proofs.Formats.Parser.Per.Category`.
-/

namespace Silmaril.Formats.Parser

open CategoryTheory

/-! ## Bundled PERs -/

namespace CarrierPER

variable {S : Type}

@[simp] theorem toPER_rel (P : CarrierPER S) : P.toPER.rel = P.rel := rfl
@[simp] theorem ofPER_rel (R : Formats.PER S) : (ofPER R).rel = R.rel := rfl
@[simp] theorem ofPER_toPER (P : CarrierPER S) : ofPER P.toPER = P := rfl
@[simp] theorem toPER_ofPER (R : Formats.PER S) : (ofPER R).toPER = R := rfl

theorem toPER_dom (P : CarrierPER S) (s : S) : P.toPER.Dom s ↔ s ∈ P.Dom := Iff.rfl

theorem toPER_mono {P Q : CarrierPER S} (h : P ≤ Q) : P.toPER ≤ Q.toPER := h

end CarrierPER

/-! ## Objects correspond, morphisms do not -/

namespace PerObj

@[simp] theorem ofPerObject_toPerObject (X : PerObj.{0}) : ofPerObject X.toPerObject = X := rfl
@[simp] theorem toPerObject_ofPerObject (X : Formats.PerObject) :
    (ofPerObject X).toPerObject = X := rfl

@[simp] theorem toPerCat_obj (X : PerObj.{0}) : toPerCat.obj X = X.toPerObject := rfl

/-- Every existing PER presentation is the image of a carrier with a PER. -/
theorem toPerCat_obj_surjective : Function.Surjective toPerCat.obj :=
  fun X => ⟨ofPerObject X, rfl⟩

/-- On a representative, the induced map of quotients applies the carrier function. -/
theorem toPerCat_map_mk {X Y : PerObj.{0}} (f : X ⟶ Y) (x : {s // X.per.toPER.Dom s}) :
    (toPerCat.map f).hom (Quotient.mk _ x) = Quotient.mk _ ((Hom.toMap f).fn x) := rfl

/-- Not full: the empty quotient of a nonempty carrier maps to the empty quotient of
`Empty`, but no carrier function `Unit → Empty` exists. -/
theorem toPerCat_not_full : ¬ toPerCat.Full :=
  Proofs.Formats.Parser.Per.Category.toPerCat_not_full

/-- Not faithful: `id` and `not` on `Bool` with the empty PER induce the same (empty)
map of quotients. -/
theorem toPerCat_not_faithful : ¬ toPerCat.Faithful :=
  Proofs.Formats.Parser.Per.Category.toPerCat_not_faithful

end PerObj

/-! ## `ParseAST.Obj` and `EncCat₂` are isomorphic categories -/

namespace ParseAST

theorem Obj.toEncCat₂_comp_ofEncCat₂ : Obj.toEncCat₂ ⋙ Obj.ofEncCat₂ = 𝟭 Obj.{0, 0} := rfl

theorem Obj.ofEncCat₂_comp_toEncCat₂ : Obj.ofEncCat₂ ⋙ Obj.toEncCat₂ = 𝟭 Silmaril.EncCat₂ := rfl

/-- The isomorphism of categories `ParseAST.Obj.{0, 0} ≌ EncCat₂`, with identity
unit and counit. -/
def Obj.encCat₂Equiv : Obj.{0, 0} ≌ Silmaril.EncCat₂ :=
  CategoryTheory.Equivalence.mk Obj.toEncCat₂ Obj.ofEncCat₂ (Iso.refl _) (Iso.refl _)

theorem CarrierObj.toEncCat_comp_ofEncCat (S : Type) :
    CarrierObj.toEncCat S ⋙ CarrierObj.ofEncCat S = 𝟭 (CarrierObj.{0, 0} S) := rfl

theorem CarrierObj.ofEncCat_comp_toEncCat (S : Type) :
    CarrierObj.ofEncCat S ⋙ CarrierObj.toEncCat S = 𝟭 (Silmaril.EncCat S) := rfl

/-- The isomorphism of categories `ParseAST.CarrierObj.{0, 0} S ≌ EncCat S`. -/
def CarrierObj.encCatEquiv (S : Type) : CarrierObj.{0, 0} S ≌ Silmaril.EncCat S :=
  CategoryTheory.Equivalence.mk (CarrierObj.toEncCat S) (CarrierObj.ofEncCat S) (Iso.refl _) (Iso.refl _)

/-! ## The parser PER is the existing relational PER -/

/-- The bundled parser PER is `Formats.PER.ofRelation`, i.e. `Silmaril.EncRel.per`. -/
@[simp] theorem toPER_perOf {S A : Type} (R : ParseAST S A) :
    (perOf R).toPER = Formats.PER.ofRelation R := rfl

/-- For a partial function, the parser PER is `Formats.PER.ofDecoder`. -/
theorem toPER_perOf_ofPartial {S A : Type} (f : S → Option A) :
    (perOf (ofPartial f)).toPER = Formats.PER.ofDecoder f :=
  (Formats.PER.ofDecoder_eq_ofRelation f).symm

/-- For a total function, the parser PER is `Formats.PER.kernel`. -/
theorem toPER_perOf_graph {S A : Type} (g : S → A) :
    (perOf (graph g)).toPER = Formats.PER.kernel g :=
  Formats.PER.ext fun s t => per_graph g s t

/-- Generating the parser PER and passing to quotients is the existing
`relationsToPER` on the same relation. -/
theorem perFunctor_comp_toPerCat :
    perFunctor.{0, 0} ⋙ PerObj.toPerCat = Obj.toEncCat₂ ⋙ Formats.relationsToPER := rfl

theorem perFunctor_obj_toPerObject (X : Obj.{0, 0}) :
    (perFunctor.obj X).toPerObject = Formats.relationsToPER.obj (Obj.toEncCat₂.obj X) := rfl

/-- At a fixed carrier the parser PER functor is monotone in the existing PER order. -/
theorem CarrierObj.perFunctor_toPER (S : Type) {X Y : CarrierObj.{0, 0} S} (f : X ⟶ Y) :
    ((CarrierObj.perFunctor S).obj X).toPER ≤ ((CarrierObj.perFunctor S).obj Y).toPER :=
  CarrierPER.toPER_mono (leOfHom ((CarrierObj.perFunctor S).map f))

end ParseAST

/-! ## Through CST erasure -/

namespace ParseCSTTotal

/-- Erasing witnesses, generating the PER and passing to quotients is the existing
`relationsToPER` on the support. -/
theorem perFunctor_comp_toPerCat :
    perFunctor.{0} ⋙ PerObj.toPerCat =
      erase ⋙ ParseAST.Obj.toEncCat₂ ⋙ Formats.relationsToPER := rfl

end ParseCSTTotal

end Silmaril.Formats.Parser
