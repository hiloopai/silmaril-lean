# Web Tiles resource assembly through the parser category

This note covers the bytes-to-typed-tile seam between the relational parser category
(`Silmaril.Formats.Parser`), the abstract Web Tiles foundation (`Silmaril.Semantics.WebTiles`,
see [web-tiles.md](web-tiles.md)) and the bounded HTML parser (`Silmaril.Parse.Html`). It does
not depend on a manifest format.

## Modules

| Module | Region | Contents |
| --- | --- | --- |
| `Silmaril.Formats.Parser.Tile.Defs` | Formats | adapters, profiles, inputs, relational and executable assembly |
| `Silmaril.Formats.Parser.Tile.Thms` | Formats | compatibility, fallback and missing-data theorems |
| `Silmaril.Proofs.Formats.Parser.Tile` | Formats | their proofs |
| `Silmaril.Formats.Parser.Tile.Examples` | Formats | kernel-checked toy-typed, raw and identity-bytes examples |
| `Silmaril.Parse.HtmlTile.Defs` | Parse | the HTML parser as a `ParserObj` and as a tile profile |
| `Silmaril.Parse.HtmlTile.Examples` | Parse | kernel-checked HTML tile examples |

The HTML adapter lives in the `Parse` region because `Formats` cannot import `Parse`, which
depends on `Wasm` and therefore on `Formats`. `regions.toml` adds `Formats` to the `Parse` deps in
a separate commit.

## Interfaces

* Adapters as parser objects: `ParserObj.ofPartial parse`, `identityObj` (AST = input bytes) and
  `Silmaril.Parse.Html.parserObj`.
* `Tile.Profile` is the abstract tile AST parameterised by subresource AST types: a kind type, a
  parser object per kind, and a classifier from the declared media type and path. `Tile.Typed P`
  is `Σ k, (P.obj k).AST`. `Tile.Manifest P` is the existing `TileManifest (Typed P)`, so every
  resource is still `SubresourceAst.raw` or `SubresourceAst.typed`.
* Instantiations: `rawProfile`/`rawExec` (no kinds, everything raw) and
  `bytesProfile`/`bytesExec` (each resource typed by the identity-bytes adapter).
* Bytes side: `Declared Ref` (path, acquisition key, optional media type), `Resolver Ref :=
  Ref → Option Bytes` and `TileInput Ref`. `Ref` is a parameter so a path-, CID- or blob-keyed
  manifest reader can supply it.
* `Mode.strict` requires classified resources to parse. `Mode.lenient` is `Parser.fallback` from
  the typed parse to the raw bytes.
* Relational specification: `entryRel`, `EntryAssembles`, `Assembles`. Executable:
  `ExecProfile`, `entry?`, `entries?` and `assemble?`, with `AssemblyError.missingData`,
  `parseFailed` and `missingRoot`.

## Theorems

`assemble?_eq_ok_iff` gives exact agreement between the executable and relational assemblies.
`not_assembles_of_missing` and `assemble?_missing` show that missing data rejects the tile.
`assembles_lenient_of_strict` and `assemble?_lenient_of_strict` show that lenient mode extends
strict mode. `entryRel_lenient_of_accepts` and `entryRel_lenient_of_reject` show that it equals
strict mode where the typed parser accepts and keeps exactly the raw bytes where it rejects.
`assemble?_lenient_ok` shows that lenient assembly succeeds once every resource resolves and `/`
is declared. `assembles_rawProfile_iff` and `entryRel_bytesProfile` cover the two
instantiations.

## Limits and missing adapters

* Manifest readers are not included. A MASL Bundle Mode reader, CAR and AT blob acquisition
  produce a `TileInput` and a `Resolver`. Resolver integrity (CID, size) is the caller's
  obligation and is not asserted.
* ECMAScript, CSS and SVG adapters are not included. Each one adds a kind and a `ParserObj` to a
  profile. There are no script, document, style or rendering semantics.
* HTML classification is an exact `text/html` match, or with no media type a `/` or `.html`
  path. Media-type parameters are not interpreted.
* The executable assembly needs a partial-function parser per kind. Ambiguous relational parsers
  use `Assembles` directly.

## Checks

```sh
docker build --network host -f .devcontainer/Dockerfile -t silmaril-check .
# in the container, on a copy of the repository:
lake build --wfail Silmaril.Formats.Parser.Tile.Examples Silmaril.Parse.HtmlTile.Examples
bash scripts/check-layout.sh
```
