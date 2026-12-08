module

public import Silmaril.Formats.Dasl.MaslSchema.Defs
public import Silmaril.Formats.JsonSchema.Thms
public import Silmaril.Formats.Dasl.Masl.Tile
import Silmaril.Proofs.Formats.Dasl.MaslSchema

/-!
# MASL processor ⇔ MASL Bundle schema

For a MASL tree `v` and its DASL instance `inst v`:

* `validate_of_bundle` (schema ⇒ processor): if `inst v` is valid against `MaslBundle.bundle`
  and passes `MaslBundle.targetsResolve`, then `Masl.validate v` holds in Bundle Mode, provided
  the tree has unique member names (`Masl.wellFormed?`) and its `version` is not a DRISL float
  (`MaslBundle.drislVersionInteger`).
* `bundle_of_validate` (processor ⇒ schema): `Masl.validate v` in Bundle Mode gives schema
  validity and `targetsResolve`, provided the App Manifest members meet their schema types
  (`ManifestValid`). No other side condition: `validate` already implies unique names, and its
  integer check implies the schema's.
* `bundle_authoring_iff`: the two layers' strict authoring verdicts agree exactly, with every
  difference named: schema validity (`Valid`, at some fuel) with `authoringChecks` is
  the processor's `validate` in Bundle Mode plus `ManifestValid` plus `imagesResolve`.
* `tile_authoring_iff`: the same for the Web Tiles schema `MaslBundle.tile` and the processor's
  `Masl.tileManifest`.
* `validate_of_authoring`: the executable form, from a `MaslBundle.authoring` verdict at any fuel.

Each side condition is necessary: `Examples` decides a counterexample for each one.
-/

@[expose] public section

namespace Silmaril.Formats.Dasl.MaslSchema

open Silmaril.Formats.JsonSchema

/-- Schema ⇒ processor, for trees with unique names and an integer `version`. -/
theorem validate_of_bundle {v : Masl.Value} (wf : Masl.wellFormed? v = true)
    (hver : MaslBundle.drislVersionInteger v = true)
    (valid : Valid dialect MaslBundle.bundle (inst v))
    (targets : MaslBundle.targetsResolve (inst v) = true) :
    Masl.validate v = true ∧ Masl.classify v = some .bundle :=
  Proofs.Formats.Dasl.MaslSchema.validate_of_bundle wf hver valid targets

/-- Processor ⇒ schema, in Bundle Mode, when the App Manifest members are schema-typed. -/
theorem bundle_of_validate {v : Masl.Value} (h : Masl.validate v = true)
    (bundle : Masl.classify v = some .bundle) (manifest : ManifestValid (inst v)) :
    Valid dialect MaslBundle.bundle (inst v) ∧ MaslBundle.targetsResolve (inst v) = true :=
  Proofs.Formats.Dasl.MaslSchema.bundle_of_validate h bundle manifest

/-- Schema validity includes the App Manifest property types. -/
theorem manifest_of_bundle {v : Masl.Value} (valid : Valid dialect MaslBundle.bundle (inst v)) :
    ManifestValid (inst v) :=
  Proofs.Formats.Dasl.MaslSchema.manifest_of_bundle valid

/-- The two strict authoring verdicts, with every difference named. -/
theorem bundle_authoring_iff {v : Masl.Value} (wf : Masl.wellFormed? v = true)
    (hver : MaslBundle.drislVersionInteger v = true) :
    (Valid dialect MaslBundle.bundle (inst v) ∧ MaslBundle.authoringChecks (inst v) = true) ↔
      (Masl.validate v = true ∧ Masl.classify v = some .bundle ∧ ManifestValid (inst v) ∧
        MaslBundle.imagesResolve (inst v) = true) :=
  Proofs.Formats.Dasl.MaslSchema.bundle_authoring_iff wf hver

/-- Web Tiles: the `tile` schema with `authoringChecks` is the processor's `tileManifest`, with
the same named differences as `bundle_authoring_iff`. -/
theorem tile_authoring_iff {v : Masl.Value} (wf : Masl.wellFormed? v = true)
    (hver : MaslBundle.drislVersionInteger v = true) :
    (Valid dialect MaslBundle.tile (inst v) ∧ MaslBundle.authoringChecks (inst v) = true) ↔
      (Masl.tileManifest v = true ∧ ManifestValid (inst v) ∧
        MaslBundle.imagesResolve (inst v) = true) :=
  Proofs.Formats.Dasl.MaslSchema.tile_authoring_iff wf hver

/-- A float `version` fails `drislVersionInteger` (it is a side condition, not a theorem of the
schema). -/
theorem drislVersionInteger_float (f : Cbor.Drisl.Float64Bits)
    (t : RawSyn String Masl.Scalar .obj) :
    MaslBundle.drislVersionInteger
      (.map (.objCons "version" (.scalar (.data (.number (.float f)))) t)) = false :=
  Proofs.Formats.Dasl.MaslSchema.drislVersionInteger_float f t

/-- The executable schema verdict, at any fuel, implies the processor's. -/
theorem validate_of_authoring {v : Masl.Value} {fuel : Nat} (wf : Masl.wellFormed? v = true)
    (hver : MaslBundle.drislVersionInteger v = true)
    (h : MaslBundle.authoring MaslBundle.bundle fuel (inst v) = some true) :
    Masl.validate v = true ∧ Masl.classify v = some .bundle :=
  Proofs.Formats.Dasl.MaslSchema.validate_of_authoring wf hver h

end Silmaril.Formats.Dasl.MaslSchema
