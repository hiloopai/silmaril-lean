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

## Limits and follow-ups

* Manifest readers aren't included. A MASL reader (e.g. one built on `Masl.tileWith?` and its
  link profiles), CAR and AT blob acquisition produce a `TileInput` and a `Resolver`. Resolver
  integrity (for example `Masl.verifiedAcquisition`) is the caller's obligation and isn't
  asserted here.
* Concrete resource adapters aren't included: HTML, ECMAScript, XML/SVG and CSS are separate
  follow-ups. Each adds a kind and a `ParserObj` to a profile. No module in `Formats` can import
  `Parse` (a region cycle), so the adapters for `Parse` parsers need a legal home. The candidates
  are a new leaf integration region, or a direct `Formats` dependency of `Parse`. Either is its
  own `regions.toml` change.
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
