module
public import Silmaril.Formats.Transport.Defs
public import Silmaril.Formats.Parser.Reindex.Defs

/-!
# Decoders and codecs as carrier arrows

`Formats.Parser.Reindex` reindexes fixed-carrier formats along any *carrier
arrow* `P : ParseAST T S` (a relation reading a `T`-value as zero or more
`S`-values). The transport layer `Formats.Transport` is its specialization to
partial maps. This module names the specialization; it adds no second
reindexing:

* `Decoder.toArrow d := ParseAST.ofPartial d.decode`, so that
  `reindex d.toArrow` is `d.pullFormat` and `pull d.toArrow` is `d.pullRel`;
* `Codec.toCoArrow c := ParseAST.coPartial c.encode`, so that
  `reindex c.toCoArrow` is `c.pushFormat`.

Both identities hold by `rfl` (`Silmaril.Formats.Transport.Arrow.Thms`). The
hypotheses correspond: `Fits d.toArrow` is `supportedBy d.decode`, implied by
`Decoder.Covers`; for a codec, saturation along `toCoArrow` is automatic, so
`Fits c.toCoArrow` is `Codec.EncodesOn`.
-/
@[expose] public section
namespace Silmaril.Formats.Transport
variable {Outer Inner : Type}

/-- A decoder as a carrier arrow: each outer value is read as its decoding. -/
def Decoder.toArrow (d : Decoder Outer Inner) : Parser.ParseAST Outer Inner :=
  Parser.ParseAST.ofPartial d.decode

/-- A codec's encoder as a carrier arrow: an outer value is read as every inner
value encoded to it (at most one, by the round trip). -/
def Codec.toCoArrow (c : Codec Outer Inner) : Parser.ParseAST Outer Inner :=
  Parser.ParseAST.coPartial c.encode
end Silmaril.Formats.Transport
