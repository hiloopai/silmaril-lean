module

public import Silmaril.Formats.Dasl.Masl.Defs
public import Silmaril.Formats.JsonSchema.MaslBundle.Defs

/-!
# MASL processor against the MASL JSON Schemas

This module compares two independent MASL developments on the same documents:

* the MASL processor (`Silmaril.Formats.Dasl.Masl`): strict authoring validation `Masl.validate`
  and its mode classification `Masl.classify`, over the ordered DRISL tree `Masl.Value`;
* the schema layer (`Silmaril.Formats.JsonSchema.MaslBundle`): the JSON Schema 2020-12 document
  `MaslBundle.bundle` with DRISL links, evaluated over the DASL instance of the same tree, plus
  `MaslBundle.authoringChecks`, the cross-reference rules a schema cannot express.

Neither side is redefined here. The only definitions are the instance of a tree (`inst`, the
#9475 reader `ofDrisl?`, which never fails) and the App Manifest part of the schema
(`manifestProperties`), which is *selected* from the `masl` definition of `MaslBundle.maslDefs`
by property name, not restated.

The correspondence (`Thms`) is exact up to these named differences:

| Difference | Direction it breaks | Side condition |
| --- | --- | --- |
| Single Mode and documents with neither `src` nor `resources` | MASL ⇒ schema | `classify v = some .bundle` |
| App Manifest member types (`name`, `icons`, `sizing`, …) | MASL ⇒ schema | `ManifestValid` |
| `icons` / `screenshots` `src` must name a resource | MASL ⇒ schema | `imagesResolve` |
| DRISL float `1.0` equals `1` in JSON Schema | schema ⇒ MASL | `drislVersionInteger` |
| Duplicate member names anywhere in the tree | schema ⇒ MASL | `Masl.wellFormed?` |

Each row has a kernel-checked counterexample in `Examples`. The DRISL decoder rejects duplicate
names, so the last row matters only for trees built by hand (this module does not prove that the
decoder's output is `wellFormed?`). The Web Tiles schema `MaslBundle.tile` against
`Masl.tileManifest` has the same side conditions.

Not compared: the consumer reading (`Masl.effective?`, which `Examples` shows accepting documents
both authoring layers reject), the CAR header obligations and `tileCar`, the AT schemas
(`tileAt`, `tileAtJson`) and blob profiles, and integrity (bytes against CIDs).
-/

@[expose] public section

namespace Silmaril.Formats.Dasl.MaslSchema

open Silmaril.Formats.JsonSchema Silmaril.Formats.JsonSchema.Dasl

/-- Schema instances over the CIDs of the MASL processor. -/
abbrev Inst := JsonSchema.Dasl.Value Masl.Cid

/-- The dialect of the MASL schemas over those CIDs. -/
abbrev dialect : Dialect (Atom Masl.Cid) := MaslBundle.dialect Masl.Cid

/-- The DASL instance of a MASL tree, through the schema layer's DRISL reader `ofDrisl?`, which
never fails (`Dasl.ofDrisl_isSome`); the default is never used. -/
def inst (v : Masl.Value) : Inst := (ofDrisl? v).getD .null

/-- The `properties` of the `masl` definition shared by every MASL schema with DRISL links. -/
def maslProperties : List (String × Schema) :=
  match ((MaslBundle.maslDefs MaslBundle.cidLink MaslBundle.cidLink).lookup "masl") with
  | some (.obj keywords) => siblingProperties keywords
  | _ => []

/-- Web App Manifest and Web Tiles members that the schema types but MASL's authoring rules do
not mention. -/
def manifestNames : List String :=
  ["name", "short_name", "description", "background_color", "theme_color", "categories", "icons",
    "screenshots", "sizing"]

/-- The schema's App Manifest properties, selected from `maslProperties`. -/
def manifestProperties : List (String × Schema) :=
  maslProperties.filter (manifestNames.contains ·.1)

/-- The instance meets the schema's App Manifest property types. -/
def ManifestValid (j : Inst) : Prop :=
  Decides dialect MaslBundle.bundle (.obj [.properties manifestProperties]) j true

end Silmaril.Formats.Dasl.MaslSchema
