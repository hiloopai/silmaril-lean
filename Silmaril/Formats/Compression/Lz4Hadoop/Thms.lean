module

public import Silmaril.Formats.Compression.Lz4Hadoop.Defs
import Silmaril.Proofs.Formats.Compression.Lz4Hadoop

/-! The codec-5 reader decodes exactly the `Frames` profile within its output budget. -/

public section

namespace Silmaril.Formats.Compression.Lz4Hadoop

/-- Soundness: a successful decode is the profile's denotation, within budget. -/
theorem decode_sound {budget : Nat} {input out : List UInt8} (read : decode budget input = .ok out) :
    Frames input out ∧ out.length ≤ budget :=
  Proofs.Formats.Compression.Lz4Hadoop.decodeFrames_sound read

/-- Completeness: every profile stream within budget decodes to its denotation. -/
theorem decode_complete {budget : Nat} {input out : List UInt8} (frames : Frames input out)
    (fits : out.length ≤ budget) : decode budget input = .ok out :=
  Proofs.Formats.Compression.Lz4Hadoop.decodeFrames_complete frames (Nat.le_refl _) fits

theorem decode_eq_ok_iff {budget : Nat} {input out : List UInt8} :
    decode budget input = .ok out ↔ Frames input out ∧ out.length ≤ budget :=
  ⟨decode_sound, fun ⟨frames, fits⟩ => decode_complete frames fits⟩

end Silmaril.Formats.Compression.Lz4Hadoop
