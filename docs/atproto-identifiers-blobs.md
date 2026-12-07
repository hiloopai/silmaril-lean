# AT Protocol identifiers and blob references

A first-class, schema-agnostic slice of the AT Protocol: the identifier syntaxes and the
`blob` reference, over the existing [DRISL/DASL typed data model](atproto-dasl.md). It is meant to
be the layer a Web Tiles transport builds on. It is not a Lexicon validator, a resolver, or a
repository implementation.

## Contracts

| Header | Contract |
| --- | --- |
| [`Formats.Atproto.Identifier`](../Silmaril/Formats/Atproto/Identifier/Defs.lean) | Lexical validators on `List Char` and validated subtypes of `String`: `Nsid`, `RecordKey`, `Tid`, `Did`, `Handle`, the `AtIdentifier` union, and the restricted (Lexicon `at-uri`) `AtUri` with its `Path` (repo, collection, or collection and record key). Accessors: `Nsid.authority`, `Nsid.name`, `Nsid.authorityDomain`, `Did.method`, `Did.identifier`, `Handle.tld`. Normalization checks are separate from validity. |
| [`Formats.Atproto.Identifier.Thms`](../Silmaril/Formats/Atproto/Identifier/Thms.lean) | A handle is never a DID, so `AtIdentifier.parse?` is unambiguous. `AtUri.parse?` and `AtUri.render` are inverse in both directions (`AtUri.parse_eq_some_iff`): an accepted string is the rendering of its parse, so structured equality is string equality and parsing never normalizes. No authority, NSID or record key contains `/`. |
| [`Formats.Atproto.Identifier.Conformance`](../Silmaril/Formats/Atproto/Identifier/Conformance.lean) | Every positive and negative vector of `atproto-interop-tests` `syntax/` for NSIDs, record keys, TIDs, DIDs, handles, at-identifiers and AT URIs (`Vectors`, generated), and the spec examples, checked by `#guard` when the module builds. |
| [`Formats.Atproto.Blob`](../Silmaril/Formats/Atproto/Blob/Defs.lean) | `BlobRef Link` (a `raw` CID, MIME type, `Int64` size) over `Drisl.OrderedATProto Link`, for any `CidCodec`. `toModel` writes the four fields in DRISL key order; `ofModel?` reads them; `blobRefs?` extracts every blob of a node in document order and fails on a map that declares `$type: "blob"` but is malformed. `describes` checks a reference's CID (SHA-256) and size against bytes; `ofBytes?` builds the DASL reference. `LegacyBlobRef.ofModel?` reads the deprecated form only on request. |
| [`Formats.Atproto.Blob.Thms`](../Silmaril/Formats/Atproto/Blob/Thms.lean) | Written references read back; read references are well-formed; a written node contains exactly its blob and exactly its CID link; `ofBytes?` succeeds below `2^63` bytes with a nonempty MIME type and the result describes the bytes. |
| [`Formats.Atproto.Blob.Conformance`](../Silmaril/Formats/Atproto/Blob/Conformance.lean) | The `data-model` fixture's blob, from its CBOR and its JSON, and the written node's exact bytes; both blob cases of `data-model-invalid.json`; codec, MIME, size, `$type` and extension-field cases; legacy reading; and a SHA-256 cross-check. |

## Lexical validity, policy and resolution

The three are kept apart.

1. **Lexical validity** is all the validators decide: pure string checks against the pinned rule
   lists (`atproto-nsid`, `atproto-record-key`, `atproto-tid`, `atproto-did`, `atproto-handle`,
   `atproto-at-uri` in [`references.bib`](../references.bib)), as Lexicon string formats use them.
   Where a rule list and a reference regex leave room, the interop vectors decide. One vector
   conflicts with the spec: `nsid_syntax_valid.txt` accepts an NSID whose domain authority has
   283 characters, over the spec's 253. The upstream README makes the spec the authority, so
   `Nsid.valid` rejects it and `Conformance` checks that rejection explicitly. Validators accept
   unnormalized input (an uppercase handle, an uppercase NSID authority), as the reference
   implementations do; `Handle.normalizeChars`, `Nsid.normalizeChars` and `AtUri.normalized`
   are for contexts, such as records, that compare identifiers as strings.
2. **Static policy** is what the specs say must fail without consulting the network:
   `Did.blessedMethod` (`plc`, `web`), `Handle.disallowedTld` (`.alt`, `.arpa`, `.example`,
   `.internal`, `.invalid`, `.local`, `.localhost`, `.onion`) and `Handle.isInvalidMarker`
   (`handle.invalid`). A caller applies them explicitly. Method-specific DID syntax (for example
   `did:web` being hostname-only) is not checked.
3. **Resolution** is out of scope. Nothing here resolves a handle to a DID, a DID to a document or
   PDS, an NSID authority to a Lexicon, or an AT URI to a record. `Nsid.authorityDomain` is only
   the spec's reversed-segment string. An AT URI is not a strong reference: pair it with a CID
   when the content matters.

The AT URI type is the restricted form `"at://" AUTHORITY [ "/" COLLECTION [ "/" RKEY ] ]`. The
full syntax (queries, JSON-Pointer fragments, percent-encoding, other path shapes) and NSID globs
are not modelled.

## Generic blobs and Tile constraints

`BlobRef` is the generic `blob` type: the protocol fields and their generic constraints only.

- The `ref` must have the `raw` codec. Which hashes are allowed is the CID profile's choice:
  `Cid .dasl` is atproto's blessed SHA-256 blob CID; `Cid .bdasl` also admits BLAKE3.
- Unknown `$`-prefixed fields are ignored, as the data model asks; other unknown fields are
  rejected. Writers emit only the four fields.
- The MIME type is a nonempty string and is not checked against the bytes.
- Lexicon `blob` constraints (`accept`, `maxSize`) belong to schema validation. Web Tiles
  constraints on which resources a tile may reference belong to the MASL and tile layers. A
  transport composes those predicates with `BlobRef.wellFormed`; neither is assumed here.
- A blob is "always referenced and managed in the context of an individual account (DID)".
  That context, and how bytes are fetched, are the caller's; `describes` only checks that given
  bytes match a reference.

The CAR and repository layers, MASL, tile semantics and Lexicon/JSON Schema are separate.

## Vectors

`Silmaril/Formats/Atproto/Identifier/Vectors.lean` is generated from
`bluesky-social/atproto-interop-tests@056e5741` (CC0), with each input file's SHA-256 checked:

```sh
git clone https://github.com/bluesky-social/atproto-interop-tests /tmp/atproto-interop-tests
git -C /tmp/atproto-interop-tests checkout 056e5741bb330757205d6b16db5266fffcae937b
python3 -I scripts/atproto/interop-vectors.py /tmp/atproto-interop-tests --check
```
