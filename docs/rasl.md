# RASL URLs and retrieval

A formalization of [RASL — Retrieval of Arbitrary Structures & Links](https://dasl.ing/rasl.html)
(`dasl-rasl` in [`references.bib`](../references.bib): last updated 2026-02-23, status
Stabilising, retrieved 2026-12-07, sha256 `cdbad25f…`). It covers the `rasl` URL scheme, the
parse algorithm, the meaning of a RASL URL, its canonical wire form, and the optional HTTP
retrieval method. Retrieval is abstract: nothing here contacts a network.

The normative specs it relies on:

- **[cid]** (`dasl-cid`, already pinned). The existing
  [`Formats.Cbor.Drisl.Cid`](../Silmaril/Formats/Cbor/Drisl/Cid/Defs.lean) supplies `Cid .dasl`
  and its canonical string codec. No new CID model is introduced.
- **[url]** (`whatwg-url`, commit snapshot `4f461b81`, last updated 19 November 2026). Only the
  parts RASL uses are modelled, as a bounded profile (below).

## Contracts

| Header | Contract |
| --- | --- |
| [`Formats.Rasl.Url`](../Silmaril/Formats/Rasl/Url/Defs.lean) | **General URL syntax.** A bounded WHATWG basic-URL-parser profile for non-special schemes, without a base URL: preprocessing, scheme, `//` authority (raw userinfo before the last `@`, opaque host, port ≤ 65535), raw path, query percent-encoded with the query set, raw fragment. It also has `application/x-www-form-urlencoded` parsing up to UTF-8 decoding. Results are three-valued: `ok`, `failure`, `unsupported`. Special schemes and IPv6 literals are `unsupported`. Nothing here is RASL-specific. |
| [`Formats.Rasl.Host`](../Silmaril/Formats/Rasl/Host/Defs.lean) | **Valid `https` host strings** on ASCII input: domains (UTS #46 strict ToASCII reduced to ASCII, which covers STD3, `CheckHyphens`, DNS lengths and ends in a number), IPv4-address strings and `[`IPv6-address strings`]`. Punycode labels and a trailing dot are `unsupported`. The label rule reuses `Atproto.label`. |
| [`Formats.Rasl`](../Silmaril/Formats/Rasl/Defs.lean) | **Registration, dispatch, interpretation and meaning.** `registeredSchemes = [rasl]`. `parse` dispatches on the lowercased scheme, then `interpret` runs steps 2–6 of "parse a RASL URL": the host must read as `Cid .dasl`, and `hint` tuples are kept when valid. `Parsed` holds the URL record, the CID and the hints. `RaslUrl` (CID + hints) is the meaning. `RaslUrl.render` is the canonical form. `parseRel` is the parse as a `Formats.Parser.ParseRel` over UTF-8 bytes. |
| [`Formats.Rasl.Thms`](../Silmaril/Formats/Rasl/Thms.lean) | `parse_ok`: a successful parse has scheme `rasl` and a host equal to its CID's rendering. `interpretRecord_meaning_congr`: meaning depends only on host and query, not on path, fragment, userinfo or port. `parse_render`, `parse_render_meaning`: the canonical rendering parses back to its URL. `render_injective`. `parseRel_functional`. |
| [`Formats.Rasl.Host.Thms`](../Silmaril/Formats/Rasl/Host/Thms.lean) | A valid host has only `[A-Za-z0-9.-[]:]`. `verdict_handle`: an AT Protocol handle is a valid host when no label has `-` in positions 3 and 4. Without that condition it is false: `ab--cd.bsky.social` is a valid handle and an invalid host. |
| [`Formats.Rasl.Fetch`](../Silmaril/Formats/Rasl/Fetch/Defs.lean) | **Abstract retrieval.** `Request` (GET/HEAD, hint, CID; no credential, cookie or negotiation fields), `wellKnownUrl` (`https://` + hint + `/.well-known/rasl/` + CID), an untrusted `Network` relation, `Network.Reaches` (every 3xx followed as a 307, method kept), `Fetch` (some hint, GET, verified CID, `application/octet-stream`), `FetchUrl`, and `blobUrl` for AT Protocol blob references. |
| [`Formats.Rasl.Fetch.Thms`](../Silmaril/Formats/Rasl/Fetch/Thms.lean) | `Fetch.cid_eq`: over every network, returned data has the requested CID. `Fetch.digest_eq`: two results share their SHA-256 digest; equal data would need collision resistance, which is not assumed. `Fetch.mediaType`, `Fetch.mono`, `Fetch.not_nil`. `Fetch.blob`: data retrieved for a blob's raw CID satisfies the CID half of `BlobRef.describes`. |
| [`Formats.Rasl.Conformance`](../Silmaril/Formats/Rasl/Conformance.lean), [`Fetch.Examples`](../Silmaril/Formats/Rasl/Fetch/Examples.lean) | The spec's examples verbatim, plus about 70 acceptance, rejection and `unsupported` fixtures, checked by `#guard`. The spec's `kitten.jpg` walk-through is modelled as a network that redirects with a 302, with the guarantee over an adversarial network. |

## Spec coverage

| RASL text | Where | Status |
| --- | --- | --- |
| `rasl` scheme as "the entry point into RASL semantics" | `registeredSchemes`, `parse` | Covered. Dispatch to `rasl` only is an explicit choice: the parse steps never compare the scheme. |
| Authority is a DASL CID | `interpretRecord`, `Cid .dasl` | Covered. The host is opaque, so case and percent-encoding are significant. |
| Path "empty or `/`", "expected to be ignored"; *RASL Pathing* | `Record.path`, `interpretRecord_meaning_congr` | Covered. Any path is accepted and has no meaning. The canonical form uses `/`. |
| Query "parsed according to CGI rules", `hint` entries | `Url.formParse`, `hintValues`, `collectHints` | Covered, as the URL Standard's `application/x-www-form-urlencoded` parser. |
| Parse step 1: parse with the URL Standard | `Url.parse` | Bounded profile (below). |
| Parse step 2: `host` as *cid*; invalid → failure | `interpretRecord` | Covered. A missing host fails, and so does an IPv6 host. |
| Parse step 3: keep `hint` values that are valid `https` hosts | `collectHints`, `Host.verdict` | Covered for ASCII values. Others are `unsupported`. |
| Parse step 4: return parts, *cid*, *hints* | `Parsed` | Covered. Path, userinfo and fragment are raw text. |
| Fetch: hints from the URL or elsewhere | `Fetch` takes any hint list, `FetchUrl` | Covered. |
| Fetch: request URL | `wellKnownUrl` | Covered, checked against the spec's example. |
| Fetch: GET or HEAD, stateless, no negotiation | `Method`, `Request` | Covered by construction. Data guarantees are stated for GET bodies only. |
| Fetch: prioritisation, parallelism | — | Not modelled. `Fetch` is the set of all possible results. |
| Fetch: redirects; non-307 treated as 307 | `Network.Reaches` | Covered: any 3xx keeps the method. `Location` resolution and loop limits belong to the network relation. |
| Fetch: none succeed → failure | `Fetch` | The result set is empty (`Fetch.not_nil` for no hints). |
| Fetch: media type `application/octet-stream` | `Retrieved`, `Fetch.mediaType` | Covered. |
| Fetch: CID of data must match | `verifies`, `cidOf`, `Fetch.cid_eq` | Covered, with the requested CID's codec. Whether DRISL-codec data is DRISL is another layer. |
| Server advice ("servers are encouraged…") | — | Not normative for clients; not modelled. |

## The bounded URL profile

The profile follows the URL Standard's basic URL parser step by step for non-special schemes with
no base URL. It does not claim to be an RFC 3986 or WHATWG implementation. No WHATWG model is
formalized, so the correspondence is argued per step, not proved:

- **Failures** are exactly the standard's failure points on these inputs:
  `missing-scheme-non-relative-URL`, `host-missing` (credentials or port with no host),
  `host-invalid-code-point` (forbidden host code points in an opaque host), `port-invalid` and
  `port-out-of-range`. Nothing else in the standard can fail for a non-special scheme.
- **Unsupported**:
  - special schemes, which use other host and path rules;
  - hosts beginning with `[`, because the IPv6 parser is not modelled. RASL still decides them,
    since an IPv6 address is never a CID string, so `rasl://[::1]/` is a RASL failure.
  - In `Host`: Punycode labels, trailing dots, and non-ASCII values (IDNA).
- **Not computed**: path segments, dot-segment removal and the percent-encoding of path, userinfo
  and fragment; URL serialization; the `URLSearchParams` UTF-8 decode, except to tell ASCII
  values, valid non-ASCII UTF-8 values (undecided) and invalid UTF-8 (U+FFFD, never a valid
  host) apart.

The URL fixtures were cross-checked against Node.js 26's WHATWG `URL`: host, port, path, query,
fragment and `searchParams`. The cross-check script is not part of the repository. Host validity
(the "valid host string" author rules) is stricter than what browsers' host *parsers* accept, and
has no executable reference there. Its fixtures follow the cited definitions.

## Not covered

- A WHATWG URL model, and so any theorem relating `Url.parse` to the standard. Special schemes,
  IPv6 parsing, IDNA and Punycode, URL serialization.
- Actual network behaviour, DNS, TLS, HTTP semantics beyond the observed response kinds, request
  prioritisation, redirect limits and relative `Location` resolution.
- Future path semantics ("may be used in a future iteration").
- BLAKE3 (BDASL) CIDs: RASL names DASL CIDs, which are SHA-256 only.
