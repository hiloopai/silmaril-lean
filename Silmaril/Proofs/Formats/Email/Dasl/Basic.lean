module

public import Silmaril.Formats.Email.Dasl.Codec

public section

namespace Silmaril.Proofs.Formats.Email.Dasl

open Silmaril.Formats.Email.Dasl
open Silmaril.Formats.Dasl

theorem node_roundtrip (obj : Object) : Object.fromNode? obj.toNode = some obj := by
  cases obj with
  | bare key =>
    change (Shape.raw.decode? (Shape.raw.encode key)).map _ = _
    rw [Shape.raw.recovers]; rfl
  | parsed view =>
    change (Shape.parsed.decode? (Shape.parsed.encode view)).map _ = _
    rw [Shape.parsed.recovers]; rfl
  | parsedRaw both =>
    change (Shape.paired.decode? (Shape.paired.encode both)).map _ = _
    rw [Shape.paired.recovers]; rfl

end Silmaril.Proofs.Formats.Email.Dasl
