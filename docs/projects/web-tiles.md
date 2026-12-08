# Web Tiles foundation

This project adds an abstract Lean foundation for the Web Tiles security boundary. It is
deliberately independent of JavaScript, DOM, CSS, SVG, document semantics, and byte parsers.

## Source and scope

The authoritative Web Tiles source used here is Robin Berjon, [Web Tiles], DASL, source revision
`47b79cfc1016a505100ca86d3eae07105c797d3d` (`tiles.md`, SHA-256
`ed47aa3cf282045acdf640b871fa8209b6fd86003cbfd468a87399139525f478`). The companion protocol
source is [Tiles Protocols], revision `a2e270a6160cee5aacc73580d0d0a59aa03fcc48` (`tiles-protocols.md`,
SHA-256 `a35d993d44701f52462b5a15ee0d9e6e6345f70cfe5d132f29a7c6bd941ec0ec`). Both sources were
retrieved from the public `darobin/dasl.ing` repository on 2026-12-07. The published specification
is stabilising, so this module records the cited abstract requirements without presenting a browser
conformance result.

The source requires a MASL Bundle Mode manifest with `name`, `resources`, and a `/` root entry. It
describes AT blob references and CAR packaging as acquisition mechanisms. It prescribes a CSP
profile, a unique tile origin, and host-mediated communication. The protocol source reserves
`/.well-known/web-tiles/` for protocol resources and treats the loaded protocol API as a black box.

## Lean interfaces

* `TileManifest Ast` is parameterised by the resource AST family. Each resource is either `raw`
  bytes or a typed `Ast` node, and the manifest carries the root-entry obligation.
* `TileOrigin` distinguishes an opaque tile origin from a network origin. `NetworkOrigin` keeps
  scheme, host, and port explicit without claiming URL parsing or canonicalisation.
* `CspDirective` and `CspPolicy` represent classified CSP grammar. `CspPolicy.allows` selects an
  explicit directive regardless of its position, preserves an explicit empty source list as a
  deny-list, and uses `default-src` only as the defined fallback. `script-src-attr` is represented
  by `FetchKind.scriptAttr` and falls back to `script-src` when absent. The model does not parse
  header bytes or cover the complete CSP grammar, URL canonicalisation, nonce/hash sources, or
  browser enforcement.
* `standardCsp` includes typed `sandbox` flags, including the seven flags in the pinned profile.
  Other response headers from the source remain outside this foundation.
* `TileEnvironment Request Response` gives a typed `HostApi` and a `ConnectionPolicy`. The
  `invoke` operation is the checked host-call seam and returns no response when the origin/channel
  endpoint is unauthorized. The underlying `HostApi.call` remains a host-supplied primitive.
* `TileMachine` is the abstract execution seam. It receives the environment and typed request,
  and returns a state plus optional response. No concrete JavaScript execution is included.

`Silmaril.Semantics.WebTiles.Thms` proves that an authorized connection has a matching grant, that
a policy with no grant matching an endpoint denies it, that checked invocation denies unauthorized
endpoints, and that explicit CSP directives win independently of directive order. It also checks
the standard profile's manifest, object, base, and script-attribute denials. These are properties
of the abstract model.

## Data passing protocol

The data protocol served at `/.well-known/web-tiles/data.js` is modelled in
`Silmaril.Semantics.WebTiles.Data`; see [web-tiles-data.md](web-tiles-data.md).

## Parser and AST integration plan

The format-agnostic parser category is a parallel effort and is intentionally not duplicated here.
The integration adapter should consume its eventual byte-to-AST interface and instantiate
`SubresourceAst Ast` for MASL manifests and the resource families they name. Evidence in the Web
Tiles source requires at least the following families.

* MASL Bundle Mode metadata with a resource-path map, `name`, and `/` root entry.
* Raw resource bytes with content type and size metadata. The AT variant needs blob references,
  exact byte size, and an upload media type. The CAR variant needs MASL metadata plus CAR roots and
  version fields.
* Resource paths for HTML, JavaScript, styles, images, and other declared subresources. Their
  concrete syntax remains outside this foundation.
* Reserved protocol resources under `/.well-known/web-tiles/`, with a typed protocol API supplied
  by the host.

The adapter must preserve raw bytes and declared metadata when a parser cannot or should not
interpret a resource. It should be added only once the parser category publishes its API.

## Checks

The host sandbox lacks `lake` and `elan`, so the pinned devcontainer is built and the targeted
command is run with the host network:

```sh
docker build --network host -f .devcontainer/Dockerfile -t silmaril-lean-webtiles-check .
docker run --network host --user root --rm -v /work/repo:/src:ro \
  silmaril-lean-webtiles-check bash -lc \
  'rm -rf /tmp/repo && cp -a /src /tmp/repo && cd /tmp/repo && \
   export HOME=/home/vscode PATH=/home/vscode/.elan/bin:$PATH && \
   lake build --wfail Silmaril.Semantics.WebTiles.Thms'
```

Both commands passed on the current revision, including the CSP and checked-invocation
regressions. `git diff --check` and `bash scripts/check-layout.sh` also passed on the current
revision.

[Web Tiles]: https://dasl.ing/tiles.html
[Tiles Protocols]: https://dasl.ing/tiles-protocols.html
