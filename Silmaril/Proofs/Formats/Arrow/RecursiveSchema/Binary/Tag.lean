module

public import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Defs

namespace Silmaril.Proofs.Formats.Arrow.RecursiveSchema.Binary

open Silmaril.Formats.Arrow.RecursiveSchema
open Silmaril.Formats.Arrow.RecursiveSchema.Binary

private theorem tag_exact {tag : Nat} {kind : Kind}
    (selected : Wire.KindTag Kind.wire (some Kind.boolean) (some Kind.binary) tag kind) :
    tag = kind.tag := by
  cases selected with
  | native _ => rfl
  | boolean same => cases same; rfl
  | binary same => cases same; rfl

public theorem header_tag {bytes : KBytes} {position : Nat} {field : Wire.FieldHeader Kind}
    (accepted : header bytes position = .ok field) : Wire.fieldTypeTag bytes position = .ok field.kind.tag := by
  unfold header at accepted
  cases loaded : Wire.taggedFieldHeader Kind.wire (some Kind.boolean) (some Kind.binary) bytes position with
  | error cause => simp [loaded, Except.map] at accepted
  | ok checked =>
    have equality : checked.header = field := by simpa [loaded, Except.map] using accepted
    rw [← equality, ← tag_exact checked.kind]
    exact checked.original

end Silmaril.Proofs.Formats.Arrow.RecursiveSchema.Binary
