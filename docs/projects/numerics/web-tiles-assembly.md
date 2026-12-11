# Web Tiles resource assembly through the parser category

`Silmaril.Formats.Parser.Tile` is the generic seam that turns resource bytes into a Web Tiles tile.
It sits between the relational parser category (`Silmaril.Formats.Parser`) and the abstract Web
Tiles foundation (`Silmaril.Semantics.WebTiles`, see [web-tiles.md](web-tiles.md)). It doesn't
depend on any manifest format or concrete resource parser, and it lives entirely in the `Formats`
region (whose deps include `Semantics`).

## Modules

| Module | Contents |
| --- | --- |
| `Silmaril.Formats.Parser.Tile.Defs` | adapters, profiles, inputs, relational and executable assembly |
| `Silmaril.Formats.Parser.Tile.Thms` | contract, compatibility, fallback and missing-data theorems |
| `Silmaril.Proofs.Formats.Parser.Tile` | their proofs |
| `Silmaril.Formats.Parser.Tile.Examples` | kernel-checked typed, raw, identity-bytes, failure and metadata examples |

## Interfaces

* Adapters as parser objects: `ParserObj.ofPartial parse` and `identityObj`, whose AST is the
  input bytes.
* `Tile.Profile` is the abstract tile AST parameterised by subresource AST types. It has a kind
  type, a parser object per kind, and a classifier from the declared media type and path.
  `Tile.Typed P` is `Σ k, (P.obj k).AST`. `Tile.Manifest P` is the existing
  `TileManifest (Typed P)`, so every resource is still `SubresourceAst.raw` or
  `SubresourceAst.typed`.
* Instantiations: `rawProfile`/`rawExec` has no kinds, so everything stays raw.
  `bytesProfile`/`bytesExec` types each resource with the identity-bytes adapter.
* The bytes-side input has three parts:
  * `Declared Ref`: the path, an acquisition key, an optional media type, and further name/value
    `metadata` carried unchanged;
  * `Resolver Ref := Ref → Option Bytes`;
  * `TileInput Ref`.

  `Ref` is a parameter, so a manifest reader can supply a path, a CID or a blob key.
* Relational specification: `entryRel`, `EntryAssembles`, `Assembles`.
* Executable assembly: `ExecProfile`, `entry?`, `entries?` and `assembleWith?`. `assemble?` is
  `assembleWith?` in strict mode. Errors are `AssemblyError.missingData`, `parseFailed` and
  `missingRoot`.
* `annotate input tile` pairs each declaration, with its metadata, with its assembled resource.
  This keeps what `TileManifest` doesn't store.

## Contract

* An unclassified resource stays raw in every mode (`entry?_unclassified`, `entryRel_none`).
* In `Mode.strict`, the default and the mode of `assemble?`, a classified resource whose parser
  rejects its bytes is an error (`entry?_strict_reject`, `assemble?_strict_reject`).
* `Mode.rawFallback` is the explicit opt-in that keeps such a resource raw, through
  `Parser.fallback`. It agrees with strict mode wherever the typed parser accepts
  (`entry?_rawFallback_reject`, `entryRel_rawFallback_of_accepts`,
  `entryRel_rawFallback_of_reject`).

## Further theorems

* `assembleWith?_eq_ok_iff` and `assemble?_eq_ok_iff`: the executable and relational assemblies
  agree exactly.
* `not_assembles_of_missing` and `assembleWith?_missing`: missing data rejects the tile.
* `assembles_rawFallback_of_strict` and `assembleWith?_rawFallback_of_strict`: raw fallback
  extends strict mode.
* `assembleWith?_rawFallback_ok`: raw-fallback assembly succeeds once every resource resolves and
  `/` is declared.
* `annotate_of_assembles`: annotation keeps every declaration.
* `assembles_rawProfile_iff` and `entryRel_bytesProfile` cover the two instantiations.

## HTML profile and the MASL producer (`Silmaril.Markup.Tile`)

The `Markup` leaf region (deps `Formats`, `Parse`) instantiates the seam end to end:

* `htmlExec` is a one-kind `ExecProfile`. Its parser object is `Markup.Html.htmlParserObj`
  (`htmlExec_obj`, by `rfl`). A resource is classified as HTML exactly when its declared media
  type is `text/html`, the same rule `adaptResource` uses with `htmlResourceParser`. Every other
  resource is unclassified and stays raw.
* `inputOf` turns the `RawTile` of the MASL producer `Formats.WebTiles.parseRawTile` into a
  `TileInput RawResource`. The acquisition key is the producer's `RawResource`, so the MASL path,
  CID, full metadata value, media type and acquired bytes stay attached. `resolveRaw` reads the
  bytes the producer already acquired.
* `load? mode lookup bytes` runs the pipeline: manifest bytes, then producer validation and
  acquisition through the caller's `ResourceLookup`, then assembly. `LoadError` separates
  producer errors (invalid manifest, missing resource) from assembly errors.
* The theorems are:
  * `entry_unclassified`, `entry_strict_reject` and `entry_rawFallback_reject`: the contract for
    HTML resources;
  * `entry_of_adaptResource`: a typed `adaptResource` result is the seam's typed entry;
  * `load?_sound`: a successful load is a producer result plus a relational assembly;
  * `load?_annotated`: every producer resource stays beside its entry.
* `Markup.Tile.Examples` renders a MASL manifest to bytes and runs `load?` with `#guard`. The
  checks cover typed HTML, a raw PNG, strict failure on a rejected `text/html` resource, explicit
  raw fallback, a producer-reported missing resource, and the metadata kept with each entry. The
  resource-level contract is also checked in the kernel.

No CID is checked against its bytes; the lookup stays the caller's acquisition boundary.

## HTML and SVG profile (`Silmaril.Markup.Tile.Svg`)

`markupExec` adds an SVG kind next to HTML. It composes `Markup.Html.htmlParserObj` with
`Formats.Xml.Adapter.svgParserObj` (`markupExec_obj_html` and `markupExec_obj_svg`, by `rfl`).
`loadWith? E` is the producer-to-assembly pipeline for any profile. `load?` is unchanged and equals
`loadWith? htmlExec` (`load?_eq_loadWith?`).

| declared media type | kind |
| --- | --- |
| `text/html` | `html`, as in `htmlExec` |
| `image/svg+xml` | `svg`, by `Formats.Svg.parse?` |
| anything else, including `application/xml`, `text/xml` and none | unclassified, raw |

* An `image/svg+xml` resource that the SVG parser rejects (not namespace-well-formed XML, a root
  other than SVG-namespace `svg`, UTF-16, or anything else outside the XML parser's limits) is
  `parseFailed` in strict mode. It stays raw only under `Mode.rawFallback`. The theorems are
  `entry_svg_strict_reject` and `entry_svg_rawFallback_reject`.
* For every resource not declared `image/svg+xml`, `markupExec` assembles exactly what `htmlExec`
  does (`entry_eq_html`).
* Typed SVG bytes are well-formed XML (`svg_typed_wellFormed`).
* `Markup.Tile.Svg.Examples` runs the byte pipeline on a manifest with HTML, SVG,
  `application/xml` and PNG resources. The checks cover:
  * typed HTML and SVG, with raw XML and PNG;
  * the unchanged `load?` result;
  * strict SVG rejection and explicit raw fallback;
  * a producer-reported missing resource;
  * metadata.
* Generic XML typing, CSS and ECMAScript kinds, and any SVG semantics are not included.

## Limits and follow-ups

* The seam itself includes no manifest reader. The MASL producer (`parseRawTile`, strict
  authoring validation with DRISL links) is connected through `Markup.Tile` above. CAR, AT blob
  acquisition and the consumer reading `Masl.tileWith?` are not connected yet. Resolver
  integrity (for example `Masl.verifiedAcquisition`) is the caller's obligation and isn't
  asserted here.
* HTML (`Markup.Tile`) and SVG (`Markup.Tile.Svg`) are the concrete resource kinds. ECMAScript,
  CSS and generic XML kinds are follow-ups: each adds a kind and a `ParserObj`. Profiles that combine parsers from `Parse`
  and `Formats` belong in the `Markup` leaf region.
* There are no script, document, style or rendering semantics.
* The executable assembly needs a partial-function parser per kind. Ambiguous relational parsers
  use `Assembles` directly.

## Checks

```sh
docker build --network host -f .devcontainer/Dockerfile -t silmaril-check .
# in the container, on a copy of the repository:
lake build --wfail Silmaril.Formats.Parser.Tile.Examples
bash scripts/check-layout.sh
```
