module

public import Silmaril.Formats.Compression.Lz4Raw.History.Defs
import Silmaril.Proofs.Formats.Compression.Lz4Raw.Sound

public section

namespace Silmaril.Formats.Compression.Lz4Raw.History

open Silmaril.Formats.Compression.Lz4Raw

theorem recent_length_le (bytes : List UInt8) : (recent bytes).length ≤ limit := by
  simp [recent, limit]
  omega

theorem recent_eq_self_of_length {bytes : List UInt8} (h : bytes.length ≤ limit) :
    recent bytes = bytes := by
  simp [recent, h]

theorem advance_length_le (history block : List UInt8) :
    (advance history block).length ≤ limit :=
  recent_length_le _

theorem history_preserves_suffix {history block : List UInt8} :
    advance history block = recent (history ++ block) := rfl

/-- A linked match can read bytes from the prior block and can overlap the
current output. This theorem exposes the exact joined source used by the
decoder. -/
theorem expand_cross_block {history literals tail : List UInt8} {offset length : Nat}
    (offsetPositive : 0 < offset)
    (available : offset ≤ (history ++ literals).length)
    (_tailValid : TailValid (some length) tail.length) :
    expand history (.more ⟨literals, offset, length⟩ (.final tail)) =
      .ok (literals ++ (Deflate.copyBack offset (history ++ literals) length).drop
        (history ++ literals).length ++ tail) := by
  simp only [expand, expand.go, List.length_append, List.nil_append]
  rw [ite_eq_left ⟨offsetPositive, by simpa [List.length_append] using available⟩]
  rw [ite_eq_left (by simp [TailValid])]

end Silmaril.Formats.Compression.Lz4Raw.History
