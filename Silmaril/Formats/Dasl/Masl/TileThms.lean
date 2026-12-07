module

public import Silmaril.Formats.Dasl.Masl.Tile
import Silmaril.Proofs.Formats.Dasl.Masl

@[expose] public section

namespace Silmaril.Formats.Dasl.Masl

theorem tile_scalar_invalid : tileManifest (.scalar (.data .null) : Value) = false := by
  rfl

theorem at_tile_scalar_invalid : atTileManifest (.scalar (.data .null) : Value) = false := by
  rfl

/-- A consumed tile is in Bundle Mode, ignores any top-level `src`, and has a
`/` resource. -/
theorem tileWith_bundle {profile : Profile} {value : Value} {model : Effective}
    (h : tileWith? profile value = some model) :
    model.mode = .bundle ∧ model.src = none ∧ model.resources.any (·.path == "/") :=
  Proofs.Formats.Dasl.Masl.tileWith_bundle h

/-- A tag-42 link is never a JSON `$link` wrapper. -/
theorem link_not_jsonLink {value : Value} {cid : Cid} (h : link? value = some cid) :
    jsonLink? value = none :=
  Proofs.Formats.Dasl.Masl.link_jsonLink h

/-- No value is both a DRISL-form and a JSON-form AT blob. -/
theorem atBlob_disjoint {value : Value} {blob : AtBlob} (h : atBlobCbor? value = some blob) :
    atBlobJson? value = none :=
  Proofs.Formats.Dasl.Masl.atBlob_disjoint h

/-- A verified upload fixes both the CID and the declared size. -/
theorem verifiedUpload_sound {cidOf : List UInt8 → Cid} {blob : AtBlob} {bytes : List UInt8}
    (h : verifiedUpload cidOf blob bytes = true) :
    cidOf bytes = blob.ref ∧ bytes.length = blob.size :=
  Proofs.Formats.Dasl.Masl.verifiedUpload_sound h

/-- The declared size is not integrity evidence: a matching size admits a
failed CID check whenever the CID construction disagrees. -/
theorem sizeMatches_not_verified (cidOf : List UInt8 → Cid) (blob : AtBlob) (bytes : List UInt8)
    (size : sizeMatches blob bytes = true) (other : cidOf bytes ≠ blob.ref) :
    sizeMatches blob bytes = true ∧ verifiedAcquisition cidOf blob.ref bytes = false := by
  simp [verifiedAcquisition, size, other]

end Silmaril.Formats.Dasl.Masl
