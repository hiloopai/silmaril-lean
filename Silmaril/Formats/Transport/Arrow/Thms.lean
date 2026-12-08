module
public import Silmaril.Formats.Transport.Arrow.Defs
public import Silmaril.Formats.Transport.Thms
public import Silmaril.Formats.Parser.Reindex.Thms
public import Silmaril.Formats.Parser.Per.Category.Thms

/-!
# Transport as the partial-map case of carrier-arrow reindexing

The equations here are definitional: `Formats.Transport` and
`Formats.Parser.Reindex` agree on partial maps, and each hypothesis of one is
translated into the other.
-/
@[expose] public section
namespace Silmaril.Formats.Transport
open CategoryTheory Silmaril.Formats.Parser Silmaril.Formats.Parser.ParseAST
variable {Outer Inner α : Type}

namespace Decoder

theorem pull_toArrow (d : Decoder Outer Inner) (E : EncRel Inner α) :
    pull d.toArrow E = d.pullRel E := rfl

/-- Reindexing along the decoder's arrow is `pullFormat`, across the identity
bridge `CarrierObj ≌ EncCat`. -/
theorem reindex_toArrow_comp_toEncCat (d : Decoder Outer Inner) :
    CarrierObj.reindex d.toArrow ⋙ CarrierObj.toEncCat Outer =
      CarrierObj.toEncCat Inner ⋙ d.pullFormat := rfl

theorem pullFormat_eq_reindex (d : Decoder Outer Inner) :
    d.pullFormat = CarrierObj.ofEncCat Inner ⋙ CarrierObj.reindex d.toArrow ⋙
      CarrierObj.toEncCat Outer := rfl

/-- Fitting the decoder's arrow is exactly Transport's support condition. -/
theorem fits_toArrow_iff (d : Decoder Outer Inner) (X : EncCat Inner) :
    Fits d.toArrow X.rel ↔ supportedBy d.decode X := by
  exact (fits_ofPartial_iff (d := d.decode) (R := X.rel)).trans
    ⟨fun h t a k => h k, fun h _ _ k => h _ _ k⟩

theorem fits_toArrow_of_covers (d : Decoder Outer Inner) {X : EncCat Inner}
    (h : d.Covers X.rel.Encodable) : Fits d.toArrow X.rel :=
  (d.fits_toArrow_iff X).mpr (d.supportedBy_of_covers h)

/-- The parser PER of a reindexed format is Transport's generated PER. -/
theorem toPER_perOf_pull_toArrow (d : Decoder Outer Inner) (E : EncRel Inner α) :
    (perOf (pull d.toArrow E)).toPER = PER.ofRelation (d.pullRel E) := rfl

/-- On fitting formats both sides' PER comparisons give the direct pullback. -/
theorem toPER_perOf_pull_toArrow_of_covers (d : Decoder Outer Inner) (E : EncRel Inner α)
    (h : d.Covers E.Encodable) :
    (perOf (pull d.toArrow E)).toPER = d.pullPER (PER.ofRelation E) :=
  d.generated_eq_direct E h

end Decoder

namespace Codec

theorem pull_toCoArrow (c : Codec Outer Inner) (E : EncRel Inner α) :
    pull c.toCoArrow E = c.pushRel E := rfl

theorem reindex_toCoArrow_comp_toEncCat (c : Codec Outer Inner) :
    CarrierObj.reindex c.toCoArrow ⋙ CarrierObj.toEncCat Outer =
      CarrierObj.toEncCat Inner ⋙ c.pushFormat := rfl

/-- The round trip makes the encoder injective, so along a codec's coarrow
saturation is automatic and fitting is just encodability. -/
theorem fits_toCoArrow_iff (c : Codec Outer Inner) (X : EncCat Inner) :
    Fits c.toCoArrow X.rel ↔ c.EncodesOn X.rel.Encodable := by
  refine (fits_coPartial_iff (e := c.encode) (R := X.rel)).trans ?_
  constructor
  · rintro ⟨h, _⟩ a ⟨b, k⟩
    exact Option.isSome_iff_exists.mp (h k)
  · intro h
    refine ⟨fun s a k => Option.isSome_iff_exists.mpr (h ⟨a, k⟩), ?_⟩
    rintro s s' a k ⟨t, hs, hs'⟩
    have : s = s' := Option.some.inj
      ((c.decode_encode hs).symm.trans (c.decode_encode hs'))
    exact this ▸ k

/-- For a canonical codec the arrow and coarrow reindex isomorphically. -/
def reindexCoArrowIso (c : Codec Outer Inner) (h : c.Canonical) :
    CarrierObj.reindex.{0, 0, 0} c.toCoArrow ≅ CarrierObj.reindex.{0, 0, 0} c.toArrow :=
  Functor.isoWhiskerRight (Functor.isoWhiskerLeft (CarrierObj.toEncCat Inner) (c.pushPullIso h))
    (CarrierObj.ofEncCat Outer)

end Codec
end Silmaril.Formats.Transport
