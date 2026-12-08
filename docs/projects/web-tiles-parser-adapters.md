# Web Tiles parser adapters

## Integration base and dependency pins

This PR is an adapter-only integration on current `main`. The dependency PRs have landed and are
not carried in this branch. The exact merged heads used for the rebase are:

| dependency | merged head |
| --- | --- |
| Web Tiles foundation #9458 | `fb95fcb5532fb4069cd3aff79911b34ae5ea7ee1` |
| relational parser #9472 | `8c7efa3b69dd381fbdd17a7f2a234b8840df3dfd` |
| MASL Web Tiles slice #9462 | `f39464d684b14d6a263ebc75a6f91baeb407e7cf` |
| bounded HTML #9456 | `851f1f870d6d886669079038739b06b32f03b8a` |

The branch is rebased onto `origin/main`, and `git diff origin/main...HEAD` contains only the five
adapter files listed below. A future rebase should use the current `main`, verify these four
ancestor SHAs, and retain only the adapter commit.

## Adapter boundary

`Silmaril.Formats.WebTiles.Adapters` parses actual MASL bytes with the MASL `parse?` function,
requires its Web Tiles Bundle Mode predicate, and loads every declared resource through
`ResourceLookup`, a caller-supplied `Cid → Option (List UInt8)` function. The result retains the
manifest bytes, validated MASL model, resource path, declared CID and metadata, optional declared
media type, and fetched resource bytes. The validated manifest is a subtype carrying the root
resource invariant.

The lookup is intentionally an acquisition boundary. This draft does not verify CID content,
implement CAR membership, perform AT blob checks, or claim that a fetched byte string came from a
particular transport. Those obligations remain with the caller until the corresponding interfaces
stabilise.

`ResourceMode.preserveRaw` selects raw bytes explicitly. `ResourceMode.parseTyped` selects a
typed parser and exact media type. A selected parser failure returns `TypedResourceError.parseFailed`.
It never silently becomes a raw resource. The HTML adapter uses the bounded HTML parser's
`Document` AST and `text/html` classification. Other AST families can be added through the same
typed parser structure.

The HTML adapter lives in the `Markup` leaf region, because the bounded HTML parser is in `Parse`
and `Formats` does not import `Parse` (see [markup.md](markup.md)). Migration:
`Silmaril.Formats.WebTiles.htmlResourceParser` → `Silmaril.Markup.WebTiles.htmlResourceParser`,
`Silmaril.Formats.WebTiles.htmlParserObj` → `Silmaril.Markup.Html.htmlParserObj`,
`Silmaril.Formats.WebTiles.html_parser_functional` → `Silmaril.Markup.Html.htmlParserObj_functional`.

## Byte fixtures and checks

`Adapters.Examples` renders a MASL value to bytes, parses those bytes through the raw tile adapter,
and loads a declared HTML resource through a caller lookup. `Silmaril.Markup.WebTiles.Examples`
checks typed HTML adaptation of that resource and that malformed HTML fails in typed mode. The examples use a syntactically accepted fixture CID and
make no content-addressing claim.

The targeted command in the pinned container is:

```sh
docker run --network host --user root --rm -v /work/repo:/src:ro \
  silmaril-lean-webtiles-check bash -lc \
  'rm -rf /tmp/repo && cp -a /src /tmp/repo && cd /tmp/repo && \
   export HOME=/home/vscode PATH=/home/vscode/.elan/bin:$PATH && \
   lake build --wfail Silmaril.Formats.WebTiles.Adapters.Examples'
```

The adapter definitions and theorem headers are in `Silmaril.Formats.WebTiles.Adapters`. No
concrete JavaScript semantics are imported.

## Additive MASL producer for generic `TileInput`

The adapter API above is unchanged: the landed `Markup` consumers keep using `parseRawTile`,
`RawTile`, `RawResource`, `ResourceMode`, `adaptResource` and the existing theorems. The producer is
an additional entry point for the generic assembly seam `Silmaril.Formats.Parser.Tile`.

`parseMasl` parses MASL bytes with the same `parse?` function, requires the same `tileManifest`
predicate, and returns a `MaslTile`. It performs no resource acquisition. A `MaslTile` retains:

- `manifestBytes`, the original input bytes;
- `manifest`, the validated MASL model as a subtype carrying the `/` root invariant;
- `declarations`, one `MaslDeclaration` per MASL resource with its path, CID, **complete** MASL
  metadata `Value`, and declared `content-type`;
- `input`, the projection `maslInputOf name declarations : Tile.TileInput Cid`.

The projection keeps path, CID (as the resolver key) and declared media type exactly, and copies
only the string-valued entries of each resource's metadata object into `Declared.metadata`.
Non-string values (including the `src` CID link) and effective-header filtering are not part of
the projection; consumers that need them read `MaslDeclaration.metadata`, or pair assembled entries
with their declarations through `Tile.annotate`.

`maslResolve lookup : Tile.Resolver Cid` is only a name for the caller-supplied lookup. It does
not hash returned bytes against the CID, check CAR membership or AT blob metadata, or record
transport provenance; those remain caller obligations. The producer adds no HTML adapter,
`Parse`-region import, typed resource parser, or raw-fallback policy, and does not migrate any
consumer.

The targeted pinned-container command covering the compatibility fixture, the producer fixture and
the `Markup` consumers is:

```sh
docker run --network host --user root --rm -v /work/repo:/src:ro \
  silmaril-lean-webtiles-check bash -lc \
  'rm -rf /tmp/repo && cp -a /src /tmp/repo && cd /tmp/repo && \
   export HOME=/home/vscode PATH=/home/vscode/.elan/bin:$PATH && \
   lake build --wfail \
     Silmaril.Formats.WebTiles.Adapters.Examples \
     Silmaril.Markup.WebTiles.Examples \
     Silmaril.Markup.Tile.Examples \
     Silmaril.Markup.Tile.Svg.Examples'
```
