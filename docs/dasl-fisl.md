# FISL formalization

The authoritative source is [FISL — Finding Internet Structures & Links](https://dasl.ing/fisl.html),
retrieved on 2026-12-07. The retrieved generated HTML has SHA-256
`f344b9281c4e68d5a80b3e729d8f15ee16c45988ed5979ba73c276e91a6b674e` and the linked Markdown
source has SHA-256 `0a614ec975d701721ca57e22613629b05c6f3794cd34d86afa41cfc52a1914e3`.
The page identifies itself as last updated 2026-12-01 and status Hot New Stuff.

## Coverage plan

The first slice covers the standalone query data model and response readers.

* `Addr` and `Location` represent the required `url` and `addrs` fields and optional
  `publisher`, `size`, and `expires` fields.
* `validAddr`, `validLocation`, and `validLocations` enforce required presence and
  delegate DID, absolute URL, and datetime syntax to a `Profile`.
* `effectiveExpiry` and `liveAddrs` express the record expiry ceiling and client-side
  expiry filtering with a caller-supplied datetime ordering.
* `parseCid?` reuses the repository DASL and BDASL CID codecs and keeps the accepted
  CID kind visible.
* `parseJson?` and `parseJsonl?` read the two normative response shapes with the existing
  RFC JSON parser. Unknown fields are ignored and duplicate JSON keys are rejected by
  that parser.
* `parseLookupPath?` recognizes the explicit `/routing/locations/{cid}/{format}` path and
  admits only the `json` and `jsonl` formats.

The checked examples cover empty successful responses, valid records, empty-address
rejection, JSONL empty-body and newline behavior, malformed trailing JSONL lines, and
lookup-path rejection. The theorem
module proves expiry inheritance and selection, address presence, and parser rejection
of non-object responses.

## Boundaries and follow-ups

FISL defines only a lookup query interface. Indexer collection, validation, expiration,
freshness policy, cache headers, CORS, HTTP status handling, transport retrieval, CID
byte verification, and private-address safeguards remain external behavior.

The specification delegates DID syntax to [DID Core](https://www.w3.org/TR/did-core/),
absolute URL syntax to the [WHATWG URL standard](https://url.spec.whatwg.org/), and
datetime syntax to [AT Protocol Lexicon](https://atproto.com/specs/lexicon#datetime).
Those complete grammars are not duplicated here. The current `Profile` makes their
checks explicit and prevents the core from silently treating arbitrary strings as
verified identities, URLs, or datetimes.

The FISL page references [RASL](https://dasl.ing/rasl.html), [CID](https://dasl.ing/cid.html),
and [BDASL](https://dasl.ing/bdasl.html). FISL does not define a new RASL representation.
This slice therefore uses existing CID abstractions and leaves any RASL retrieval bridge
to the separate RASL task. ATFISL, delegated-routing compatibility, JSON serialization,
and HTTP route parsing are follow-ups once their owners publish stable interfaces.

## Modules

* [`Defs.lean`](../Silmaril/Formats/Dasl/Fisl/Defs.lean) contains the model, validity,
  interpretation, CID admission, and JSON/JSONL readers.
* [`Thms.lean`](../Silmaril/Formats/Dasl/Fisl/Thms.lean) contains kernel-checked properties.
* [`Examples.lean`](../Silmaril/Formats/Dasl/Fisl/Examples.lean) contains executable normative
  and rejection examples.

The implementation is intentionally independent of MASL and CAR/CAS. A later adapter can
carry FISL locations in those systems through their public headers without introducing a
competing representation.
