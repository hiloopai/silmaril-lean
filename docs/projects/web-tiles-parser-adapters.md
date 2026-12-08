# Web Tiles MASL producer

## Scope

This module is the MASL-specific producer for the generic Web Tiles assembly seam in
`Silmaril.Formats.Parser.Tile`. It parses MASL bytes, requires the Web Tiles Bundle Mode predicate,
retains the original manifest bytes and validated MASL model, and exposes declarations as a shared
`TileInput Cid`. Each `MaslDeclaration` retains its path, CID, complete MASL metadata value and
declared media type. String-valued metadata is copied into the shared declaration metadata field.

Resource bytes are acquired later through the shared `Tile.Resolver Cid` boundary. The `resolve`
definition names that boundary for callers. The generic `Tile.assemble?` and `Tile.rawExec` APIs
perform assembly. This module contains no second raw/typed resource sum, typed parser, raw fallback
policy, HTML adapter, JavaScript semantics or document semantics.

The validated manifest is a subtype carrying the MASL `tileManifest` root invariant. Invalid MASL,
non-Bundle manifests and manifests without a string name return `MaslParseError.invalidManifest`.
The producer does not verify CID content, CAR membership, AT blob metadata or transport provenance.
Those checks remain caller obligations at the resolver boundary.

## Fixtures and checks

`Adapters.Examples` renders MASL bytes, parses them, checks original-byte and declaration metadata
retention, and feeds the resulting `TileInput Cid` plus a caller resolver to generic raw assembly.
The fixture CID is syntactically accepted only and makes no content-addressing claim.

The focused command uses the pinned container and current `main` dependencies:

```sh
docker run --network host --user root --rm -v /work/repo:/src:ro \
  silmaril-lean-webtiles-check bash -lc \
  'cp -a /src /tmp/repo && cd /tmp/repo && \
   export HOME=/home/vscode PATH=/home/vscode/.elan/bin:$PATH && \
   lake build --wfail Silmaril.Formats.WebTiles.Adapters.Examples'
```

The HTML-specific adapter moved to the `Markup` leaf in #9520. The generic assembly seam is #9504.
This draft is intentionally kept separate from both changes and remains pending review.
