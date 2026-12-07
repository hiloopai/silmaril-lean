# MASL model and Web Tiles boundary

`Silmaril.Formats.Dasl.Masl.Defs` models the stabilising MASL specification dated 2026-11-20 at [dasl.ing/masl](https://dasl.ing/masl.html). It reuses the ordered DRISL model, preserving arbitrary metadata fields and exact field casing. `validate` accepts MASL objects with either single-resource `src`, bundle `resources`, both, or neither, and checks the reserved values `src`, `prev`, `$type`, `version`, `roots`, resource paths, and the cross-resource `sourcemap` and `speculation-rules` targets. `parse?` and `render?` are canonical DRISL CBOR boundaries.

`Silmaril.Formats.Dasl.Masl.Tile` adds the Web Tiles requirement from [dasl.ing/tiles](https://dasl.ing/tiles.html). `tileManifest` requires Bundle Mode, a string `name`, and a `/` resource. `atTileManifest` is a separate AT publication boundary that expects blob-shaped `src` objects containing `$type = "blob"` and a tag-42 `ref`. Ordinary MASL and CAR continue to use the generic CID `src` representation. No browser, URL, resource-fetch, or tile execution semantics are modelled.

```lean
import Silmaril.Formats.Dasl.Masl.TileThms
open Silmaril.Formats.Dasl.Masl
```

The examples in `Silmaril/Formats/Dasl/Masl/Examples.lean` cover valid single and CAR-compatible objects and invalid non-object and relative-resource inputs. The current slice does not yet validate Web App Manifest field shapes, icon and screenshot path references, `sizing`, AT blob sizes and MIME metadata, CAR block membership, or tile integrity/content hashes.
