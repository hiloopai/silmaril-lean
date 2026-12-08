# Web Tiles MASL producer and compatibility adapters

## Compatibility boundary

The #9497 public APIs remain available because the landed `Markup` consumers #9520 and #9562 use
`ResourceLookup`, `RawResource`, `RawTile`, `TileParseError`, `parseRawTile`, `rawParserObj`,
`ResourceBody`, `TypedResourceParser`, `TypedResourceError`, `ResourceMode`, `adaptResource`, and
`typed_failure_is_rejection`. No removal or signature change is made in this follow-up.

## Additive MASL producer

`parseMasl` parses MASL bytes, requires `tileManifest`, retains the original manifest bytes and a
validated manifest subtype carrying the `/` invariant, and produces `MaslTile`. Its `MaslDeclaration`
retains path, CID, complete MASL metadata and declared media type. `maslInputOf` projects these into
the shared `TileInput Cid`, while `maslResolve` names the caller-supplied `Tile.Resolver Cid`
boundary. The old raw acquisition path remains intact for existing consumers.

The producer does not verify CID content, CAR membership, AT blob metadata or transport provenance.
It adds no HTML, Parse-region import, typed resource parser or raw-fallback policy. Those remain in
#9504 and the Markup consumer layer.

## Verification

The compatibility and producer fixtures build together with:

```sh
docker run --network host --user root --rm -v /work/repo:/src:ro \
  silmaril-lean-webtiles-check bash -lc \
  'cp -a /src /tmp/repo && cd /tmp/repo && \
   export HOME=/home/vscode PATH=/home/vscode/.elan/bin:$PATH && \
   lake build --wfail \
     Silmaril.Formats.WebTiles.Adapters.Examples \
     Silmaril.Markup.WebTiles.Examples \
     Silmaril.Markup.Tile.Examples'
```

The exact-head CI and consumer migration remain coordinated follow-ups.
