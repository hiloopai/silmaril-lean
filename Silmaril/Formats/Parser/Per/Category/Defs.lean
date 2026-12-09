module

public import Silmaril.Formats.Parser.Per.Thms
public import Silmaril.Formats.Category.Thms

@[expose] public section

/-!
# Parser PERs in the existing PER category

`Silmaril.Formats.Parser.Per` sends a parser to a carrier with a PER
(`ParseAST.perFunctor : ParseAST.Obj ⥤ PerObj`).  The repository already has a
category of PERs, `Silmaril.Formats.PerCat`, reached from encoding relations by
`Silmaril.Formats.relationsToPER : EncCat₂ ⥤ PerCat`.  This module connects the two.
It does not replace either API.

## The two categories are different

| | `PerObj.{u}` (parser track) | `Formats.PerCat` (existing) |
|---|---|---|
| object | carrier `S : Type u` with `CarrierPER S` | `Formats.PerObject`: carrier `S : Type` with `Formats.PER S` |
| morphism | a function `S → S'` sending related values to related values | **any** function between the quotients `{s // s ~ s}/~` |
| universes | polymorphic | `Type` only |

So the objects at universe `0` correspond bijectively (`CarrierPER.toPER`,
`CarrierPER.ofPER`, the order isomorphism `CarrierPER.orderIsoPER`).  The morphisms
do not: a `PerObj` map is *tracked* by a carrier function, while a `PerCat` map
is extensional on equivalence classes.

`PerObj.toPerCat : PerObj.{0} ⥤ Formats.PerCat` is the identity on objects (up to
`toPER`) and sends a tracked map to the map it induces on quotients.  It is
surjective on objects, but it is **neither full nor faithful**
(`PerObj.toPerCat_not_full`, `PerObj.toPerCat_not_faithful`): values outside the
domain and the choice of representatives are forgotten, and a map of quotients
need not be induced by any total carrier function.  It is therefore not an
equivalence, and no equivalence is claimed.

## The relational categories are the same

`ParseAST.Obj.{0, 0}` and `Silmaril.EncCat₂` have the same objects
(a carrier, an AST type and a relation) and the same morphisms (a carrier
function and an AST function preserving the relation).  `ParseAST.Obj.toEncCat₂`
and `ParseAST.Obj.ofEncCat₂` are mutually inverse on the nose, an isomorphism of
categories.  Likewise `ParseAST.CarrierObj.{0, 0} S` and `Silmaril.EncCat S`
(`CarrierObj.toEncCat`, `CarrierObj.ofEncCat`).

## Compatibility (theorem module)

* `ParseAST.perFunctor_comp_toPerCat`: generating the parser PER and then passing
  to quotients is the existing `relationsToPER` after `toEncCat₂`, as an equality
  of functors.
* `ParseCSTTotal.perFunctor_comp_toPerCat`: the same through CST erasure.
* `ParseAST.toPER_perOf`: the bundled parser PER is `Formats.PER.ofRelation`
  (hence `Silmaril.EncRel.per`); `toPER_perOf_ofPartial` and `toPER_perOf_graph`
  recover `Formats.PER.ofDecoder` and `Formats.PER.kernel`.

## Stable bridge API

Codec and format code should cross between the tracks only through `CarrierPER.toPER` /
`CarrierPER.ofPER`, `PerObj.toPerObject`, `PerObj.toPerCat`,
`ParseAST.Obj.toEncCat₂` / `ofEncCat₂` and `ParseAST.CarrierObj.toEncCat` /
`ofEncCat`, and the compatibility theorems above.  The universe restriction is
inherited from `Formats.PER` and `EncCat₂`, which live in `Type`.
-/

namespace Silmaril.Formats.Parser

open CategoryTheory

/-! ## Bundled PERs on `Type` -/

namespace CarrierPER

variable {S : Type}

/-- A parser-track PER as an existing `Formats.PER`. -/
def toPER (P : CarrierPER S) : Formats.PER S := ⟨P.rel, ⟨P.symm, P.trans⟩⟩

/-- An existing `Formats.PER` as a parser-track PER. -/
def ofPER (R : Formats.PER S) : CarrierPER S := ⟨R.rel, R.laws.symm, R.laws.trans⟩

/-- On `Type`, the two bundlings of PERs are the same order. -/
def orderIsoPER (S : Type) : CarrierPER S ≃o Formats.PER S where
  toFun := toPER
  invFun := ofPER
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

end CarrierPER

/-! ## From tracked PER maps to maps of quotients -/

namespace PerObj

/-- A carrier with a PER as an existing PER presentation. -/
def toPerObject (X : PerObj.{0}) : Formats.PerObject := ⟨X.S, X.per.toPER⟩

/-- An existing PER presentation as a carrier with a PER. -/
def ofPerObject (X : Formats.PerObject) : PerObj.{0} := ⟨X.carrier, CarrierPER.ofPER X.per⟩

/-- A tracked map restricted to the domains: a `Formats.PER.Map`. -/
def Hom.toMap {X Y : PerObj.{0}} (f : X ⟶ Y) : Formats.PER.Map X.per.toPER Y.per.toPER :=
  ⟨fun x => ⟨f.toFun x.1, f.map_rel x.2⟩, fun _ _ h => f.map_rel h⟩

/-- Pass from tracked carrier maps to the maps they induce on quotients. -/
def toPerCat : PerObj.{0} ⥤ Formats.PerCat where
  obj := toPerObject
  map f := InducedCategory.homMk (TypeCat.ofHom (Hom.toMap f).quotient)
  map_id X := by
    apply InducedCategory.hom_ext
    ext q
    induction q using Quotient.inductionOn with
    | _ x => rfl
  map_comp f g := by
    apply InducedCategory.hom_ext
    ext q
    induction q using Quotient.inductionOn with
    | _ x => rfl

end PerObj

/-! ## Relational parsers on `Type` are encoding relations -/

namespace ParseAST

/-- Parsers with varying carrier as objects of `EncCat₂`: the same data. -/
def Obj.toEncCat₂ : Obj.{0, 0} ⥤ Silmaril.EncCat₂ where
  obj X := ⟨X.S, X.A, X.rel⟩
  map f := ⟨f.carrier, f.ast, fun _ _ h => f.sound h⟩

/-- Objects of `EncCat₂` as parsers with varying carrier. -/
def Obj.ofEncCat₂ : Silmaril.EncCat₂ ⥤ Obj.{0, 0} where
  obj X := ⟨X.carrier, X.ast, X.rel⟩
  map f := ⟨f.onCarrier, f.fn, fun _ _ h => f.preserves _ _ h⟩

/-- Parsers from a fixed carrier as objects of `EncCat S`. -/
def CarrierObj.toEncCat (S : Type) : CarrierObj.{0, 0} S ⥤ Silmaril.EncCat S where
  obj X := ⟨X.A, X.rel⟩
  map f := ⟨f.ast, fun _ _ h => f.sound h⟩

/-- Objects of `EncCat S` as parsers from the fixed carrier `S`. -/
def CarrierObj.ofEncCat (S : Type) : Silmaril.EncCat S ⥤ CarrierObj.{0, 0} S where
  obj X := ⟨X.ast, X.rel⟩
  map f := ⟨f.fn, fun _ _ h => f.preserves _ _ h⟩

end ParseAST

end Silmaril.Formats.Parser
