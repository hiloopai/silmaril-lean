# Fixed-width streams and compressed pages

Import `Silmaril.Prelude.Stream.Fixed.Thms` for the fixed-width conversions, or
`Silmaril.Machine.Stream.Page.Thms` for those conversions and the machine page
bridge. Both APIs live in `Silmaril.Streams`.

`FixedBits width` is a `FiniteValid` subtype with exactly `width` logical bits.
Its underlying value has the existing `bits`, `bitLength` and `zeroTail`
projections and the `toList` view. Trailing false bits before EOF count toward
the width. Width zero has one value.

| Equivalence from a fixed stream | Interpretation |
| --- | --- |
| `FixedBits.bitVecEquiv width` | One `BitVec width` whose MSB holds offset zero |
| `FixedBits.packedWordEquiv width` | The same number as a `PackedNat width` |
| `FixedBits.packedLEEquiv bytes` | A `PackedNat (8 * bytes)` whose low lane holds byte zero |

The byte-lane equivalence preserves MSB-first order **within** each octet
and puts earlier octets in lower numeric positions. For the bytes
`A3 9C 20 E7`, the whole word is `0xA39C20E7` and the lane-packed number
is `0xE7209CA3`. The theorem `FixedBits.getByte_word_reverse` gives the
lane-index relationship for all byte-aligned widths. The byte list of
`s.toByteAligned` is `s.toPackedLE.toListLE` in logical order. The
whole-word laws map `FixedBits.cat` to `BitVec.append` and an in-bounds
`FixedBits.slice` to an extraction at the corresponding LSB offset.

`Machine.Page.Page h` holds `2 ^ h` **bytes**. `PageContent h` quotients
pages by equality of all in-bounds byte reads. A branch of two equal
uniform halves can compress to a single uniform node. The two trees
represent one element of the quotient. `PageContent.packedEquiv h` uses
the existing `Page.toPacked` and `Page.ofPacked` bridge to `PackedLog h`.

`PageContent.fixedBitsEquiv h` relates the quotient to
`FixedBits (8 * 2 ^ h)`. Forward reads visit the page by byte address
with a zero tail at EOF. Backward conversion packs the stream's byte
lanes and builds a compressed representative. `PageContent.toFixedBits_compose`,
`toFixedBits_left` and `toFixedBits_right` identify page composition and the
two halves with bit-stream concatenation, take and drop at the half-page
boundary.

`PageContent.depthEquiv depth` specializes the existing height-indexed
hierarchy at `h = 2 ^ depth`. It has `2 ^ (2 ^ depth)` bytes and
`8 * 2 ^ (2 ^ depth)` bits. Each binary page operation still changes
the height by one. The separate `PageContent.page4KEquiv` uses height
12, giving 4096 bytes or 32768 bits.

The kernel examples and axiom audit are available through Lake.

```sh
lake build +Silmaril.Machine.Stream.Page.Tests
lake env lean -DwarningAsError=true -DautoImplicit=false Silmaril/Machine/Stream/Page/Tests.lean
lake env lean -DwarningAsError=true -DautoImplicit=false Silmaril/Machine/Stream/Page/Axioms.lean
```
