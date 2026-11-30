module

public import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Defs
import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Rows.Thms

@[expose] public section

namespace Silmaril.Proofs.Formats.Arrow.RecursiveSchema.Binary.Stream

open Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream
open Silmaril.Formats.Arrow.RecursiveSchema.Binary

theorem observer_sound : observer.Sound := by
  intro limits schema input offset frame observation read
  change (Rows.decode frame).map (·.observed) = .ok observation at read
  cases decoded : Rows.decode frame with
  | error cause => simp [decoded, Except.map] at read
  | ok checked =>
    simp [decoded, Except.map] at read
    subst observation
    exact Rows.decode_wire decoded

end Silmaril.Proofs.Formats.Arrow.RecursiveSchema.Binary.Stream
