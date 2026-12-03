# Email parser profiles and projections

Import `Silmaril.Formats.Email` for the public API.

**Read the two orders separately.** `Retention` orders what a successful result
keeps: `none` is bottom, `rawLink` and `parsed` are incomparable, and
`parsedPlusRaw` is top. Meet keeps only the common observations; join keeps both.
A link is a CID, not a copy of the source. `SyntaxLanguage`, in contrast, orders
sets of accepted octet strings by inclusion. Its meet and join are intersection
and union, whether or not the result has a named recognizer. The library proves
strict inclusion of ASCII IMF modern syntax into receive syntax at a fixed
edition, and inclusion of strict recursive EML transfer into receive transfer at
otherwise fixed settings. Neither says that switching alphabets or carriers
widens a language, or that one DASL object's wire shape accepts another's bytes.

**Read a morphism in the direction of loss.** `Parser` has its own input type,
output type, retention label, and `Option` parser. For `f : p ⟶ q`, a success
`p.parse x = some y` guarantees
`(f.transport x).bind q.parse = some (f.project y)`. Nothing is asserted about
failures. Composition sequences the partial input transports and composes the
total output projections. `Parser.retentionFunctor` maps the category into
`Retentionᵒᵈ`, the thin category whose arrows forget observations. A profile
inequality does not manufacture a parser morphism: a transport and square are
still required. The retention label is a contract, not an automatic inspection
of the output type.

**Use the wire adapters.** `Dasl.rawLinkParser`, `Dasl.parsedParser`, and
`Dasl.pairedParser` accept `ByteArray` through the existing `Object.decode?` and
select its bare, parsed, or paired constructor respectively. They return a
`RawCid`, `Parsed`, or `WithRaw`, not a shared output sum.

- **Wire to node:** `toRawLinkNode` and `toParsedNode` start at the unrestricted
  `pairedParser` and target `rawLinkNodeParser` and `parsedNodeParser`. Their
  transports encode the retained field as a DASL `Node` using a total shape
  encoder. They preserve every successful paired wire decode, without a
  certificate or any claim about bounded byte encodability.
- **Wire to wire:** `certifyPair?` checks that both projected objects can be
  encoded by the bounded canonical writer. `certifyPair_sound` proves a successful
  certificate retains the original bytes and witnesses paired decode success.
  `projectableParser` runs the same paired decoder on those bytes;
  `forgetCertificate` includes it into the unrestricted paired parser. The
  byte-to-byte squares are guaranteed on the certified carrier, not on arbitrary
  paired wire bytes.

```lean
import Silmaril.Formats.Email

open CategoryTheory Silmaril.Formats.Email

def pairedToBareLink (block : ByteArray) : Option Dasl.RawCid :=
  (Dasl.toRawLinkNode.transport block).bind Dasl.rawLinkNodeParser.parse

def pairedToBareBytes (block : ByteArray) : Option ByteArray :=
  (Dasl.certifyPair? block).bind Dasl.toRawLink.transport

def acceptsViaBare (block : ByteArray) : Option (ULift Unit) := do
  let input ← Dasl.certifyPair? block
  let bare ← (Dasl.toRawLink ≫ Dasl.rawLinkParser.toAcceptance).transport input
  Dasl.rawLinkParser.acceptance.parse bare
```

Both routes use the same field projections from `WithRaw`. The raw projection
neither hashes nor resolves anything; the parsed projection leaves the detail
and normalization policy untouched. For exact source,
use a `RawReader` and `RawCid.resolve?`: `rawProjection_exactSource` proves the
pair and its retained link make the same observation with that resolver. LF
normalization is provably lossy (`lf_normalization_lossy`). For EML, the
executable `Eml.plainParser` uses the existing modern ASCII hook into the
CAS-facing semantic message struct. `Eml.paired_faithful_iff` relates a stored
pair to that parser only when verified raw bytes parse and project to the stored
view. A well-formed DASL block alone does not prove this correspondence.

Run `make check CHECK_TARGETS=+Silmaril.Formats.Email.Eml.Audits` for the
warning-strict build, fixture checks, and transitive axiom audit.
