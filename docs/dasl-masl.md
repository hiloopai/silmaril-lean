# MASL model and Web Tiles boundary

Specifications covered:

- MASL, stabilising draft dated 2026-11-20: [dasl.ing/masl](https://dasl.ing/masl.html). Earlier
  source checked: `darobin/dasl.ing` `masl.md`, blob `f5b0fb820b5265c7b22393f4cf629c2ad96e5587`.
- Web Tiles, stabilising draft dated 2026-11-24: [dasl.ing/tiles](https://dasl.ing/tiles.html).
- AT Protocol data model, `blob` type and JSON `$link` encoding:
  [atproto.com/specs/data-model](https://atproto.com/specs/data-model).

```lean
import Silmaril.Formats.Dasl.Masl.Thms      -- MASL, consumer semantics, CAR context
import Silmaril.Formats.Dasl.Masl.TileThms  -- Web Tiles, AT blobs, acquisition
open Silmaril.Formats.Dasl.Masl
```

## Three layers

`Silmaril.Formats.Dasl.Masl.Defs` keeps documents as the ordered DRISL tree, so unknown and
namespaced fields are preserved. It keeps three questions apart.

| Layer | Entry points | Question |
| --- | --- | --- |
| Strict authoring | `validate` (`authoringValid`), `validateWith`, `model?`, `parse?`, `render?` | Does the author meet every MASL "must" and Lexicon type? |
| Consumer semantics | `effective?`, `effectiveWith`, `parseEffective?` | What does a conforming consumer act on? |
| Context obligations | `carHeader?`, `carHeaderValid`, `resourcesIn`; `Tile.lean` | What do CAR, Web Tiles and AT add? |

If a document fails strict authoring, the author got it wrong. The document may still be
consumable. MASL tells consumers to ignore some fields, and `effective?` does that instead of
rejecting the document:

- **Top-level `src` in Bundle Mode** ("if both `src` and `resources` are specified, then `src`
  must be ignored"). `Effective.src` is the effective single-mode resource. It is `none` in
  Bundle Mode (`effectiveWith_bundle_src`). `Model.rawSrc` keeps the field as written, and
  `Model.src` is the effective value.
- **`sourcemap` and `speculation-rules` that do not name another resource.** These include
  targets that are not strings, targets that are missing, and self-references. The header is
  dropped from that resource, and the resource and the bundle stay usable. An effective target
  always names another effective resource (`effectiveWith_target`). In Single Mode there is no
  `resources` map, so these two headers are never effective. MASL requires verify-and-ignore
  only for `sourcemap`. For `speculation-rules` it states the same "must point to another
  resource" rule without saying what consumers do; applying the same verify-and-ignore to it
  is this model's conservative choice.
- **Other HTTP-header rules.** Root headers are ignored in Bundle Mode. Headers spelled with
  other casing are ignored, and so is `content-encoding`. Any field that is not a listed header
  is ignored. Effective headers can only be listed lowercase MASL headers with string values
  (`effectiveHeader_supported`; this is one direction, not a characterisation).

Structural failures have no defined fallback, so they still reject. These are: a non-object, a
`resources` value that is not a map, a key that does not start with `/`, an entry without a
link `src`, and a single-mode `src` that is not a link.

Strict authoring also requires a top-level `src`, where present, to be a link, even in Bundle
Mode. That follows the Lexicon type `cid-link`. Consumers ignore the field in Bundle Mode
anyway. Supported headers, where present, must be strings. A root `sourcemap` or
`speculation-rules` breaks authoring in both modes. In Single Mode there is no `resources`
map for it to name. In Bundle Mode, root headers are not resource headers. Consumers ignore
both.

## CAR header context

MASL gives `version` and `roots` no meaning, but a CAR v1 header needs both. `version` must be
integer `1`, and `roots` must be an array of zero or more tag-42 CIDs and nothing else.
`carHeader?` checks only those obligations and returns the roots. `carHeaderValid` is
`validate` plus those obligations. Roots need not appear in `resources`, nor the reverse.

For "Tiles in CAR", `resourcesIn blocks model` states that every resource is in the CAR. The
caller passes the CAR's block CIDs as a list, so this layer does not depend on any CAR reader.

## Web Tiles and AT

`Silmaril.Formats.Dasl.Masl.Tile` covers the following.

- **`tileManifest`** (strict) and **`tile?`** (consumer) require Bundle Mode, a string `name`
  and a `/` resource. A consumed tile ignores any top-level `src` (`tileWith_bundle`).
  `tileHeaders` drops `speculation-rules`, as the execution context does.
- **AT blob `src`.** On AT, a resource `src` is an AT `blob` object, not a `cid-link`. In that
  object, `$type` is `"blob"`, `ref` is a link with the `raw` codec, `mimeType` is a non-empty
  string, and `size` is a non-negative integer below 2^63. Any other key must start with `$`.
  The link has two representations:
  - DRISL / DAG-CBOR, which is what is signed and hashed: `ref` is the CBOR tag-42 link
    (`atBlobCbor?`, profile `atCbor`).
  - AT JSON: `ref` is `{ "$link": "b…" }`, a map holding a base32 CID string (`atBlobJson?`,
    profile `atJson`, where `prev` and `roots` also use `$link`).

  No value is accepted by both readers (`atBlob_disjoint`). A tag-42 link inside a `$link` map
  is accepted by neither. The previous `atBlob` / `atTileManifest` accepted that shape, and
  there is now a regression for it. `AtBlob.strict` requires the `raw` codec. The compatibility
  names `atBlob`, `cidRef?`, `atResourceEntry` and `atTileManifest` read the DRISL form.
- **Declared size and verified acquisition.** `size` and `mimeType` are declared to the PDS;
  they are claims. Web Tiles requires each resource to be checked against its CID before use,
  failing with 428. `verifiedAcquisition cidOf src bytes` states that check. The caller supplies
  `cidOf`, the hash and CID construction. `verifiedUpload` adds the publisher's size check from
  the AT appendix, and `verifiedUpload_sound` shows that it fixes both the CID and the size.
  `sizeMatches_not_verified` shows that a matching size is never integrity evidence.

## Seam with the AT layer (#9486)

Draft #9486 adds a generic AT layer, `Silmaril.Formats.Atproto.Blob`. The names below
(`Atproto.Blob`, `BlobRef`, `rawSha256Cid`) come from that PR and are not on `main` yet. This
slice does not import it, so neither PR blocks the other. The two layers validate at different levels:

| | This slice (`Masl.Tile`) | #9486 (`Atproto.Blob`) |
| --- | --- | --- |
| Tree | `Ordered Cid`, with DRISL `Number` (unsigned and negative 64-bit integers, floats) and `Cid .any` | `OrderedATProto Link`, with `Int64` and no floats, parametric in a `CidCodec` (e.g. `Cid .dasl`) |
| Purpose | Reads `src` inside a tile manifest; also gives the consumer reading of MASL | Schema-agnostic `BlobRef` anywhere in a record, with `blobRefs?` and the legacy reader |
| Blob fields | `$type = "blob"`, link `ref`, non-empty `mimeType`, `0 ≤ size < 2^63`; other keys must start with `$`. Same rule as #9486 | Same fields, `size : Int64 ≥ 0`, unique keys |
| `raw` codec | `AtBlob.strict` checks it (profile `atCbor`); `atBlobCbor?` alone does not | Part of `BlobRef.wellFormed`, always checked |
| JSON `$link` form | `atBlobJson?` reads it on the same tree | Conformance converts JSON to the model through `Debug.atprotoCodec` |
| Bytes check | `verifiedAcquisition cidOf`: the caller supplies the hash | `BlobRef.describes`: SHA-256 `raw` CIDv1 and size |
| Whole-record AT data model (no floats, `Int64` everywhere) | Not checked: a MASL document may carry floats | Enforced by `OrderedATProto` / `i64Cbor` |

The intended seam: once both land, `AtBlob` maps one-to-one onto `BlobRef (Cid .any)`, with
`size` going between `Nat` and `Int64` and staying below 2^63. `verifiedAcquisition` can then
take a SHA-256 `cidOf` built from #9486's `rawSha256Cid`, which agrees with `BlobRef.describes`. An
AT tile record should also pass #9486's `OrderedATProto` reading. That adapter is follow-up work.

## The MASL JSON Schemas

`Silmaril.Formats.Dasl.MaslSchema` compares this processor with the JSON Schema layer
`Silmaril.Formats.JsonSchema.MaslBundle` (#9475) on the same tree `v`, read as a DASL instance by
the schema layer's own reader (`inst v`, through `ofDrisl?`). Neither side is restated; the only
selection is `manifestProperties`, the App Manifest part of the schema's `masl` definition.

```lean
import Silmaril.Formats.Dasl.MaslSchema.Thms
```

| Theorem | Statement |
| --- | --- |
| `validate_of_bundle` | schema-valid (`bundle`) ∧ `targetsResolve` ⇒ `validate v` in Bundle Mode, given `wellFormed? v` and `drislVersionInteger v` |
| `bundle_of_validate` | `validate v` ∧ Bundle Mode ∧ `ManifestValid` ⇒ schema-valid ∧ `targetsResolve` |
| `bundle_authoring_iff` | schema `Valid` ∧ `authoringChecks` ⇔ `validate` ∧ Bundle Mode ∧ `ManifestValid` ∧ `imagesResolve` |
| `tile_authoring_iff` | the same for the `tile` schema and `tileManifest` |
| `validate_of_authoring` | the executable `MaslBundle.authoring bundle fuel` verdict, at any fuel, gives `validate` |

Every side condition is needed, and `MaslSchema/Examples.lean` decides a counterexample for each:

| Side condition | Fails which direction | Counterexample |
| --- | --- | --- |
| `classify v = some .bundle` | processor ⇒ schema | a Single Mode document: `validate` accepts, `bundle` rejects |
| `ManifestValid` | processor ⇒ schema | `"name": 5`, or an icon with a `type`: MASL authoring does not type App Manifest members |
| `imagesResolve` | processor ⇒ schema | an icon `src` naming no resource |
| `drislVersionInteger` | schema ⇒ processor | `version` as the DRISL float `1.0`: JSON Schema compares numbers by value |
| `wellFormed?` | schema ⇒ processor | duplicate member names, which the schema reads by first occurrence |

The DRISL decoder rejects duplicate names, so `wellFormed?` only matters for hand-built trees;
this module does not prove that the decoder's output satisfies it.

Outside the correspondence, and shown by examples only: the consumer reading `effective?` accepts
documents both authoring layers reject (a string top-level `src` in Bundle Mode, a dangling
`sourcemap`, whose dropped header `consumerDroppedTargets` also reports), and the CAR header
obligations (`carHeaderValid`) are not part of `bundle`. The `tileCar`, `tileAt` and `tileAtJson`
schemas, AT blobs and integrity are not compared.

## Examples

`Silmaril/Formats/Dasl/Masl/Examples.lean` holds kernel-checked (`decide +kernel`) examples:

- Single Mode, and documents that pass or fail the CAR header obligations.
- Raw versus effective `src`, including a string `src` beside `resources`.
- Sourcemaps that dangle, point to themselves or are not strings, and speculation rules that
  point to themselves. Each is invalid for authoring, consumable, and has its header ignored.
- Headers with other casing, `content-encoding`, and root headers in Bundle Mode.
- Canonical DRISL byte strings, decoded through the DRISL round-trip theorem, and their
  `render?` result.
- Web Tiles headers.
- Both AT blob forms, the hybrid regression, negative sizes, empty MIME types and non-`raw`
  codecs.

## Residual gaps

- Web App Manifest field shapes, `icons` / `screenshots` `src` path references, and the ban on
  their `type` fields are not validated. `sizing` (Tiles Protocol: Size) is not validated
  either.
- The `link` header is not parsed, so Web Tiles' filtering of `link` to in-tile targets is not
  modelled. Neither are URL resolution, query-string stripping, the opaque origin, the
  execution-context headers or browser behaviour.
- `cidOf` is a parameter: no hash is computed here. Whether a `Cid` is a DASL CID (sha-256 or
  BLAKE3, `raw` or DRISL codec) is left to `CidProfile`. The model uses `.any`.
- The AT record wrapper (`ing.dasl.masl` `main`: `cid`, `tile`, `createdAt`) and the Lexicon
  length limits on `name` / `description` are not checked. The legacy AT blob form
  (`{cid, mimeType}`) is not accepted.
- The tile Lexicon refers to `ing.dasl.masl#masl`. If an AT tile object carried `$type` with
  that value, MASL's `$type = "ing.dasl.masl"` rule would reject it. This tension is reported
  here and not resolved.
- Reading the CAR itself (framing, block membership, root CIDs) belongs to the CAR slice.
  This layer only states the obligations.
