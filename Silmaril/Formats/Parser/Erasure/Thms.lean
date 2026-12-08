module

public import Silmaril.Formats.Parser.Erasure.Defs
public import Silmaril.Formats.Parser.CST.Thms
public import Silmaril.Formats.Parser.Category.Thms
public import Mathlib.CategoryTheory.Adjunction.Reflective
import Silmaril.Proofs.Formats.Parser.Erasure

public section

/-!
# The erasure adjunctions

At each level of `Silmaril.Formats.Parser.Erasure.Defs`, erasure to the support is
left adjoint to the canonical span:

* `ParseCSTTotal.eraseAdj : ParseCSTTotal.erase ⊣ ParseCSTTotal.canonical`
  (changing carrier and AST);
* `ParseCSTOver.eraseAdj S : ParseCSTOver.erase S ⊣ ParseCSTOver.canonical S`
  (fixed carrier);
* `ParseCST.eraseASTAdj S A : ParseCST.eraseAST S A ⊣ ParseCST.canonicalAST S A`
  (fixed carrier and AST, into `FixedAST S A`), and
  `ParseCST.eraseAdj S A : ParseCST.erase S A ⊣ ParseCST.canonical S A`, the same
  adjunction into `SupportRel S A`, built from the existing hom equivalence
  `ParseCST.eraseCanonicalHomEquiv`.

The unit at a span `X` is the map `ParseCST.toOfRel` into the canonical span of its
support, with identity endpoint maps.  The counit at a relation `R` is the identity
square from the support of `ofRel R`, which is `R` (`ParseCST.support_ofRel`); it
is an isomorphism.  Hence each canonical-span functor is fully faithful
(`canonicalFullyFaithful`) and `Reflective`: through canonical spans (which have one
witness per related pair), relational parsers form a reflective subcategory of
witness-carrying parsers, and erasure is the reflector.

## Compatibility

* The adjunctions restrict along the level inclusions: erasure and the canonical
  span commute on the nose with `ParseCSTOver.toTotal S` / `CarrierObj.incl S` and
  with `ParseCST.toOver S A` / `FixedAST.incl S A`.
* `ParseCST.erase S A` and `ParseCST.eraseAST S A` agree under the isomorphism
  `FixedAST.supportRelEquiv S A`, as do the canonical spans.
* For `Bytes`, the legacy erasure `ParseCSTOver.eraseObj` into `ParserObj` is
  `ParseCSTOver.erase Bytes` followed by `CarrierObj.toParserObj`, and is left adjoint
  to `ParserObj.toCarrierObj ⋙ ParseCSTOver.canonical Bytes`
  (`ParseCSTOver.eraseObjAdj`).  The legacy `ParseCST.eraseFixed A` into `FixedObj A`
  has the same objects as `ParseCST.eraseAST Bytes A`.
* `Bytes`, `String` and `Nat` specializations are the abbreviations
  `BytesCSTOver.eraseAdj`, `StringCSTOver.eraseAdj`, `NatCSTOver.eraseAdj` and
  `BytesCST.eraseAdj`, `StringCST.eraseAdj`, `NatCST.eraseAdj`.
-/

namespace Silmaril.Formats.Parser

open CategoryTheory
open Silmaril.Formats.Tokenization

universe u

/-! ## Changing carrier and AST -/

namespace ParseCSTTotal

/-- Maps into a canonical span are determined by their endpoint functions. -/
theorem hom_canonical_ext {X : ParseCSTTotal.{u}} {Y : ParseAST.Obj.{u, u}}
    (f g : X ⟶ canonical.obj Y) (hs : f.src = g.src) (ha : f.ast = g.ast) : f = g :=
  Proofs.Formats.Parser.Erasure.total_hom_canonical_ext f g hs ha

/-- The unit at `X`: the map of trees to the canonical span of the support, with
identity endpoint maps. -/
@[expose] def eraseUnit (X : ParseCSTTotal.{u}) : X ⟶ canonical.obj (erase.obj X) :=
  ⟨id, id, (ParseCST.toOfRel X.cst).map, fun _ => rfl, fun _ => rfl⟩

/-- The counit at `Y`: the identity square from the support of the canonical span. -/
@[expose] def eraseCounit (Y : ParseAST.Obj.{u, u}) : erase.obj (canonical.obj Y) ⟶ Y :=
  ⟨id, id, fun _ _ ⟨c, hy, ha⟩ => hy ▸ ha ▸ c.2⟩

/-- The inverse of the counit: every related pair is its own witness. -/
@[expose] def eraseCounitInv (Y : ParseAST.Obj.{u, u}) : Y ⟶ erase.obj (canonical.obj Y) :=
  ⟨id, id, fun s a h => ⟨⟨(s, a), h⟩, rfl, rfl⟩⟩

/-- Erasure is left adjoint to the canonical span, with changing carrier and AST. -/
@[expose] def eraseAdj : erase.{u} ⊣ canonical.{u} :=
  Adjunction.mkOfUnitCounit
    { unit := { app := eraseUnit
                naturality := fun _ _ _ => hom_canonical_ext _ _ rfl rfl }
      counit := { app := eraseCounit } }

@[simp] theorem eraseAdj_unit_app (X : ParseCSTTotal.{u}) :
    eraseAdj.unit.app X = eraseUnit X := rfl

@[simp] theorem eraseAdj_counit_app (Y : ParseAST.Obj.{u, u}) :
    eraseAdj.counit.app Y = eraseCounit Y := rfl

/-- The tree map of the unit is `ParseCST.toOfRel`. -/
theorem eraseAdj_unit_app_cst (X : ParseCSTTotal.{u}) :
    (eraseAdj.unit.app X).cst = (ParseCST.toOfRel X.cst).map := rfl

instance (Y : ParseAST.Obj.{u, u}) : IsIso (eraseAdj.counit.app Y) :=
  ⟨eraseCounitInv Y, rfl, rfl⟩

instance : IsIso (eraseAdj.{u}.counit) := NatIso.isIso_of_isIso_app _

/-- Erasure of the canonical span is the identity, up to the counit isomorphism. -/
noncomputable def canonicalEraseIso : canonical.{u} ⋙ erase ≅ 𝟭 _ := asIso eraseAdj.counit

/-- The canonical span with changing endpoints is fully faithful: a witness map
between canonical spans is a sound square. -/
def canonicalFullyFaithful : canonical.{u}.FullyFaithful where
  preimage f := ⟨f.src, f.ast, Proofs.Formats.Parser.Erasure.total_sound_of_canonical f⟩
  map_preimage _ := hom_canonical_ext _ _ rfl rfl
  preimage_map _ := rfl

instance : canonical.{u}.Full := canonicalFullyFaithful.full
instance : canonical.{u}.Faithful := canonicalFullyFaithful.faithful

/-- Relational parsers are a reflective subcategory of witness-carrying parsers. -/
instance : Reflective canonical.{u} where
  L := erase
  adj := eraseAdj

/-- The hom equivalence of the adjunction keeps both endpoint functions. -/
theorem eraseAdj_homEquiv_apply {X : ParseCSTTotal.{u}} {Y : ParseAST.Obj.{u, u}}
    (g : erase.obj X ⟶ Y) :
    ((eraseAdj.homEquiv X Y g).src, (eraseAdj.homEquiv X Y g).ast) = (g.carrier, g.ast) := rfl

end ParseCSTTotal

/-! ## Fixed carrier -/

namespace ParseCSTOver

variable (S : Type u)

/-- Maps into a canonical span over a fixed carrier are determined by their AST map. -/
theorem hom_canonical_ext {S : Type u} {X : ParseCSTOver S} {Y : ParseAST.CarrierObj.{u, u} S}
    (f g : X ⟶ (canonical S).obj Y) (ha : f.ast = g.ast) : f = g :=
  Proofs.Formats.Parser.Erasure.over_hom_canonical_ext f g ha

/-- The unit at `X` over a fixed carrier. -/
@[expose] def eraseUnit (X : ParseCSTOver S) : X ⟶ (canonical S).obj ((erase S).obj X) :=
  ⟨id, (ParseCST.toOfRel X.cst).map, fun _ => rfl, fun _ => rfl⟩

/-- The counit at `Y` over a fixed carrier. -/
@[expose] def eraseCounit (Y : ParseAST.CarrierObj.{u, u} S) : (erase S).obj ((canonical S).obj Y) ⟶ Y :=
  ⟨id, fun _ _ ⟨c, hy, ha⟩ => hy ▸ ha ▸ c.2⟩

/-- The inverse of the counit over a fixed carrier. -/
@[expose] def eraseCounitInv (Y : ParseAST.CarrierObj.{u, u} S) : Y ⟶ (erase S).obj ((canonical S).obj Y) :=
  ⟨id, fun s a h => ⟨⟨(s, a), h⟩, rfl, rfl⟩⟩

/-- Erasure is left adjoint to the canonical span over a fixed carrier. -/
@[expose] def eraseAdj : erase S ⊣ canonical S :=
  Adjunction.mkOfUnitCounit
    { unit := { app := eraseUnit S
                naturality := fun _ _ _ => hom_canonical_ext _ _ rfl }
      counit := { app := eraseCounit S } }

@[simp] theorem eraseAdj_unit_app (X : ParseCSTOver S) :
    (eraseAdj S).unit.app X = eraseUnit S X := rfl

@[simp] theorem eraseAdj_counit_app (Y : ParseAST.CarrierObj.{u, u} S) :
    (eraseAdj S).counit.app Y = eraseCounit S Y := rfl

instance (Y : ParseAST.CarrierObj.{u, u} S) : IsIso ((eraseAdj S).counit.app Y) :=
  ⟨eraseCounitInv S Y, rfl, rfl⟩

instance : IsIso (eraseAdj S).counit := NatIso.isIso_of_isIso_app _

/-- Erasure of the canonical span is the identity, up to the counit isomorphism. -/
noncomputable def canonicalEraseIso : canonical S ⋙ erase S ≅ 𝟭 _ := asIso (eraseAdj S).counit

/-- The canonical span over a fixed carrier is fully faithful. -/
def canonicalFullyFaithful : (canonical S).FullyFaithful where
  preimage f := ⟨f.ast, Proofs.Formats.Parser.Erasure.over_sound_of_canonical f⟩
  map_preimage _ := hom_canonical_ext _ _ rfl
  preimage_map _ := rfl

instance : (canonical S).Full := (canonicalFullyFaithful S).full
instance : (canonical S).Faithful := (canonicalFullyFaithful S).faithful

/-- Fixed-carrier relational parsers are a reflective subcategory. -/
instance : Reflective (canonical S) where
  L := erase S
  adj := eraseAdj S

/-- Fixed-carrier erasure is the restriction of erasure with changing endpoints. -/
theorem toTotal_comp_erase : toTotal S ⋙ ParseCSTTotal.erase = erase S ⋙ ParseAST.CarrierObj.incl S :=
  rfl

/-- Fixed-carrier canonical spans are the restriction of canonical spans with
changing endpoints. -/
theorem canonical_comp_toTotal :
    canonical S ⋙ toTotal S = ParseAST.CarrierObj.incl S ⋙ ParseCSTTotal.canonical :=
  rfl

/-- The fixed-carrier unit is the unit with changing endpoints at the included object. -/
theorem toTotal_map_eraseUnit (X : ParseCSTOver S) :
    (toTotal S).map (eraseUnit S X) = ParseCSTTotal.eraseUnit (toTotalObj X) := rfl

/-- The fixed-carrier counit is the counit with changing endpoints at the included object. -/
theorem incl_map_eraseCounit (Y : ParseAST.CarrierObj.{u, u} S) :
    (ParseAST.CarrierObj.incl S).map (eraseCounit S Y) =
      ParseCSTTotal.eraseCounit ((ParseAST.CarrierObj.incl S).obj Y) := rfl

/-! ### The legacy byte-level erasure -/

/-- The legacy erasure into `ParserObj` is fixed-carrier erasure followed by the
isomorphism `CarrierObj.toParserObj`. -/
theorem eraseObj_eq : eraseObj = erase Bytes ⋙ ParseAST.CarrierObj.toParserObj := rfl

/-- The legacy erasure into `ParserObj` is left adjoint to the canonical span read
through `ParserObj.toCarrierObj`. -/
def eraseObjAdj : eraseObj ⊣ ParseAST.ParserObj.toCarrierObj ⋙ canonical Bytes :=
  (eraseAdj Bytes).comp
    (CategoryTheory.Equivalence.mk ParseAST.CarrierObj.toParserObj ParseAST.ParserObj.toCarrierObj
      (eqToIso ParseAST.carrierObj_toParserObj_comp.symm)
      (eqToIso ParseAST.parserObj_toCarrierObj_comp)).toAdjunction

end ParseCSTOver

/-! ## Fixed carrier and AST -/

/-- `FixedAST S A` and `SupportRel S A` are the same order under two names. -/
def FixedAST.supportRelEquiv (S A : Type u) : FixedAST S A ≌ SupportRel S A :=
  .mk (FixedAST.toSupportRel S A) (SupportRel.toFixedAST S A) (Iso.refl _) (Iso.refl _)

namespace ParseCST

variable (S A : Type u)

/-- Erasure at fixed endpoints is left adjoint to the canonical span, into the fixed
level `FixedAST S A`. -/
def eraseASTAdj : eraseAST S A ⊣ canonicalAST S A :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X _ =>
        { toFun := fun h => ofRelLift X (leOfHom h)
          invFun := fun f => homOfLE (support_le_of_hom_ofRel f)
          left_inv := fun _ => rfl
          right_inv := fun _ => hom_ofRel_ext _ _ }
      homEquiv_naturality_left_symm := fun _ _ => rfl
      homEquiv_naturality_right := fun _ _ => hom_ofRel_ext _ _ }

/-- The unit at fixed endpoints is `ParseCST.toOfRel`. -/
theorem eraseASTAdj_unit_app (X : ParseCST S A) : (eraseASTAdj S A).unit.app X = toOfRel X :=
  hom_ofRel_ext _ _

instance : IsIso (eraseASTAdj S A).counit :=
  @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun _ =>
    ⟨homOfLE fun s a h => ⟨⟨(s, a), h⟩, rfl, rfl⟩, rfl, rfl⟩

/-- The canonical span at fixed endpoints is fully faithful. -/
def canonicalASTFullyFaithful : (canonicalAST S A).FullyFaithful where
  preimage f := homOfLE ((support_ofRel _).symm.le.trans (support_le_of_hom_ofRel f))
  map_preimage _ := hom_ofRel_ext _ _
  preimage_map _ := rfl

instance : (canonicalAST S A).Full := (canonicalASTFullyFaithful S A).full
instance : (canonicalAST S A).Faithful := (canonicalASTFullyFaithful S A).faithful

instance : Reflective (canonicalAST S A) where
  L := eraseAST S A
  adj := eraseASTAdj S A

/-- Erasure into `SupportRel` is erasure into `FixedAST` read through the isomorphism. -/
theorem erase_comp_toFixedAST : erase S A ⋙ SupportRel.toFixedAST S A = eraseAST S A := rfl

/-- Canonical spans from `SupportRel` and from `FixedAST` agree under the isomorphism. -/
theorem toSupportRel_comp_canonical :
    FixedAST.toSupportRel S A ⋙ canonical S A = canonicalAST S A := rfl

/-- The same adjunction into `SupportRel S A`, from the hom equivalence
`eraseCanonicalHomEquiv`. -/
@[expose] def eraseAdj : erase S A ⊣ canonical S A :=
  Adjunction.mkOfHomEquiv
    { homEquiv := eraseCanonicalHomEquiv
      homEquiv_naturality_left_symm := fun _ _ => rfl
      homEquiv_naturality_right := fun _ _ => hom_ofRel_ext _ _ }

/-- Fixed-endpoint erasure is the restriction of fixed-carrier erasure. -/
theorem toOver_comp_erase :
    toOver S A ⋙ ParseCSTOver.erase S = eraseAST S A ⋙ FixedAST.incl S A := rfl

/-- Fixed-endpoint canonical spans are the restriction of fixed-carrier canonical spans. -/
theorem canonicalAST_comp_toOver :
    canonicalAST S A ⋙ toOver S A = FixedAST.incl S A ⋙ ParseCSTOver.canonical S := rfl

/-- The legacy byte-level erasure `eraseFixed` has the objects of `eraseAST Bytes A`. -/
theorem eraseFixed_obj {A : Type} (X : ParseCST Bytes A) :
    (eraseFixed A).obj X = ((eraseAST Bytes A).obj X).rel := rfl

end ParseCST

/-! ## Carrier specializations -/

/-- Erasure adjunction for byte-string parsers with changing AST. -/
abbrev BytesCSTOver.eraseAdj := ParseCSTOver.eraseAdj Bytes
/-- Erasure adjunction for string parsers with changing AST. -/
abbrev StringCSTOver.eraseAdj := ParseCSTOver.eraseAdj String
/-- Erasure adjunction for natural-number parsers with changing AST. -/
abbrev NatCSTOver.eraseAdj := ParseCSTOver.eraseAdj Nat

/-- Erasure adjunction for byte-string parsers with fixed AST. -/
abbrev BytesCST.eraseAdj (A : Type) := ParseCST.eraseASTAdj Bytes A
/-- Erasure adjunction for string parsers with fixed AST. -/
abbrev StringCST.eraseAdj (A : Type) := ParseCST.eraseASTAdj String A
/-- Erasure adjunction for natural-number parsers with fixed AST. -/
abbrev NatCST.eraseAdj (A : Type) := ParseCST.eraseASTAdj Nat A

end Silmaril.Formats.Parser
