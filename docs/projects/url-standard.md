# WHATWG URL parser

`Silmaril.Formats.Url` is the reusable URL topic. Its record is independent of RASL and can
be adapted by RASL after the record and parser APIs stabilize. The parser follows the WHATWG
URL Standard basic URL parser state inventory in `Url.State`, with an explicit `Outcome` that
distinguishes a validation `Failure` from an unimplemented data boundary in `Unsupported`.

## Current slice

[`Defs.lean`](../../Silmaril/Formats/Url/Defs.lean) provides executable preprocessing, scheme
recognition, absolute and relative entry points, special and file delimiter handling, opaque
paths, authority credentials and ports, IPv4 recognition, bracketed IPv6 and non-ASCII IDNA
boundaries, path/query percent-encoding, serialization, and UTF-8 byte parsing. `Record.authority`
uses the reusable `Authority` record, so a later RASL adapter can consume its host and query
through a small mapping lemma. The checked
examples are in [`Examples.lean`](../../Silmaril/Formats/Url/Examples.lean).

`Unsupported.ipv6` marks bracketed hosts until the normative IPv6 serializer and host parser
are completed. `Unsupported.unicodeHost` is the UTS #46/IDNA boundary. These are deliberately
different from malformed-host and port failures. No DNS, browser, or network behavior is used.

## Pinned comparison data

The comparison source is WHATWG URL Standard snapshot `4f461b81a748443b235840599cea6290df40329a`
and WPT `url/resources/urltestdata.json` at commit `07dce46b2e626eb2b5a0359c9914f8d740452400`.
The fixture bytes have SHA-256
`b0e70aba2841c8c173381b0c5298a2905188742782d2373ef7254b7f5253f13f`. The pinned JSON contains
the standard's complete corpus, including base URLs, special/file URLs, opaque URLs, hosts,
queries, fragments, and expected failures. The initial inventory has 976 object cases, 305
expected failures, 346 cases with a base, 52 IPv6 spellings (20 accepted and 32 failures), and
70 non-ASCII cases (53 accepted and 17 failures). This PR does not claim corpus conformance.
The parser's exact unsupported classes are bracketed IPv6 host parsing and UTS #46/IDNA
conversion. No fixture bytes are vendored into the library.

## Phase plan

1. Complete IPv6 and IPv4 number parsing, special-port defaults, and dot-segment removal.
2. Add the UTS #46/IDNA table boundary and a generated WPT inventory with accepted, failed, and
   unsupported counts.
3. Prove serialization round trips and expose the concrete `Parser.ParseRel` adapter.
4. Add RASL's separate adapter after its API is stable. The bounded parser hierarchy can use
   `Record`, `Outcome`, and `parseBytesRel` as an instance without either foundational PR waiting
   on the other.
