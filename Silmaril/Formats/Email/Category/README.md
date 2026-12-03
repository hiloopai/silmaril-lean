# Email profile lattice and parser category

Import `Silmaril.Formats.Email.Category.Thms` for the public API.

`ParserProfile` has four named IMF syntax nodes, two bounds, and a product-shaped
order. `modernAscii ≤ receiveAscii` and `modernUtf8 ≤ receiveUtf8` use the
existing receipt inclusion theorem. ASCII and UTF-8 are incomparable because a
UTF-8 mailbox is rejected by both ASCII profiles. `raw` is the top bound for a
parser that records a CID without interpreting IMF, while `none` is the bottom
bound for an empty accepted language. Meets and joins are verified lattice
operations. RFC edition, MIME carrier, transfer mode, and retained output are
separate axes and are not silently ordered here.

`Parser` is a category of source-aware partial parsers into `Dasl.Object`.
Morphisms carry a source-preserving projection and prove the resulting parse on
the same source. The checked examples instantiate the existing bare raw-CID,
parsed-only, and parsed-plus-raw layouts. `rawPairToStructured` drops only the
raw link, `structuredToCore` drops modeled headers, and the projections compose.
The maps to `raw` rebuild a raw CID from the source because an object alone does
not contain the source bytes. `WithRaw.Faithful` and the integration resolver
remain the evidence needed to relate that CID to retrieved bytes.

```lean
import Silmaril.Formats.Email.Category.Thms

open Silmaril.Formats.Email.Category

#check ParserProfile.modernAscii_le_receiveAscii
#check Parser.rawPairToStructured
#check parserCategoryToProfiles
```

The aggregate email audit imports the definitions, laws, examples, and axiom
check. Build it with `make check CHECK_TARGETS=+Silmaril.Formats.Email.Eml.Audits`.
