module

public import Silmaril.Formats.Dasl.Object.Format.Defs
public import Silmaril.Formats.Dasl.Object.Thms
public import Silmaril.Formats.Parser.Per.Category.Defs
public import Silmaril.Formats.Transport.Defs

/-!
# The object views as partial codecs, and transport of object formats

The view pairs of `Silmaril.Formats.Dasl.Object`, `ValueObject.toValue` /
`ValueObject.ofValue?` and `NamedObject.toNamed` / `NamedObject.ofNamed?`, are
partial codecs in the sense of the shared transport API (`Silmaril.Formats.Transport`,
#9616) between the general DASL carrier (outer) and the object carrier (inner):

* `ValueObject.codec : Codec Value ValueObject`;
* `NamedObject.codec Name : Codec (Named Name) (NamedObject Name)`.

Encoding is total; decoding is defined exactly on the **supported constructors**,
`Tree.ObjectRoot`: a tree whose root is `Tree.obj` or `Tree.blob`. Dicts, lists,
scalars and references are outside the codec's domain and decode to `none`. No
other assumption is made; in particular erasure of names is not treated as
invertible (only the object views are codecs).

## Transport of formats

Formats on object carriers are moved to the general carrier by pulling back along
the decoder, using only existing functors:

* fixed carrier: `NamedObject.transportFixed Name` is #9613's
  `ParseAST.CarrierObj.toEncCat`, then #9616's `Decoder.pullFormat`, then
  `ParseAST.CarrierObj.ofEncCat`; likewise `ValueObject.transport`;
* varying names: `NamedObject.ParserFormat.transport : ParserFormat ⥤ ParseAST.Obj`
  sends `(Name, A, rel)` to the reindexed parser on `Named Name`, and a morphism
  (an injection on names and an AST map) to the parser square whose carrier map is
  `Named.rename`.
* `NamedObject.eraseTransportSquare` is the square on the general carriers from a
  pulled-back named format to the unnamed one, with carrier map `Named.erase`.

The laws (domain, canonicity, generated PER equal to the direct pullback, the
`PerCat` isomorphism, renaming and erasure compatibility) are in `Thms`.
-/

@[expose] public section

namespace Silmaril.Formats.Dasl

open CategoryTheory Silmaril.Formats.Parser Silmaril.Formats.Transport

/-- The constructors supported by the object views: an `obj` root or a `blob` root. -/
inductive Tree.ObjectRoot {Ref Name : Type} : Tree Ref Name → Prop
  | obj (name : Name) (target : Tree Ref Name) : ObjectRoot (.obj name target)
  | blob (name : Name) (bytes : ByteArray) : ObjectRoot (.blob name bytes)

/-- The object view of DASL values as a partial codec. -/
def ValueObject.codec : Codec Value ValueObject :=
  Codec.ofTotal ValueObject.ofValue? ValueObject.toValue ValueObject.ofValue?_toValue

/-- Transport unnamed object formats to DASL values. -/
def ValueObject.transport : ValueObject.ParserFormat ⥤ ParseAST.CarrierObj.{0, 0} Value :=
  ParseAST.CarrierObj.toEncCat _ ⋙ ValueObject.codec.pullFormat ⋙ ParseAST.CarrierObj.ofEncCat _

namespace NamedObject

/-- The object view of named DASL trees as a partial codec. -/
def codec (Name : Type) : Codec (Named Name) (NamedObject Name) :=
  Codec.ofTotal ofNamed? toNamed ofNamed?_toNamed

/-- Transport fixed-name object formats to named DASL trees. -/
def transportFixed (Name : Type) : FixedParserFormat Name ⥤ ParseAST.CarrierObj.{0, 0} (Named Name) :=
  ParseAST.CarrierObj.toEncCat _ ⋙ (codec Name).pullFormat ⋙ ParseAST.CarrierObj.ofEncCat _

/-- Transport object formats with varying names to named DASL trees; an injection on
names acts on the general carrier by `Named.rename`. -/
def ParserFormat.transport : ParserFormat ⥤ ParseAST.Obj.{0, 0} where
  obj X := ⟨Named X.Name, X.A, Silmaril.EncRel.pullPartial (codec X.Name).decode X.rel⟩
  map f := ⟨Named.rename f.names, f.ast, fun _ _ ⟨object, decoded, h⟩ =>
    ⟨object.rename f.names, by simp [codec, Codec.ofTotal, show ofNamed? _ = _ from decoded], f.sound h⟩⟩
  map_id _ := ParseAST.Hom.ext (funext Named.rename_id) rfl
  map_comp f g := ParseAST.Hom.ext (funext fun tree => (Named.rename_comp f.names g.names tree).symm) rfl

/-- Erasure on the general carriers, from a transported pulled-back named format to
the transported unnamed format. -/
def eraseTransportSquare (Name : Type) (X : ValueObject.ParserFormat) :
    ParserFormat.transport.obj (ofValueParserFormat Name X) ⟶
      (ParseAST.CarrierObj.incl _).obj (ValueObject.transport.obj X) :=
  ⟨Named.erase, id, fun (tree : Named Name) _ ⟨(object : NamedObject Name), decoded, h⟩ =>
    ⟨object.erase, by
      change ValueObject.ofValue? tree.erase = some object.erase
      rw [ofValue?_erase, show ofNamed? _ = some object from decoded]; rfl, h⟩⟩

end NamedObject

end Silmaril.Formats.Dasl
