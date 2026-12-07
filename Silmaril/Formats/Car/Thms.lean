module

public import Silmaril.Formats.Car.Defs

@[expose] public section

namespace Silmaril.Formats.Car

theorem checkedIndex_verified {Link : Type} [BEq Link] (verify : Link → Bytes → Bool)
    (file : File Link) : IndexVerified verify (file.checkedIndex verify) := by
  intro cid bytes hit
  unfold File.checkedIndex at hit
  split at hit
  · split at hit
    · cases hit
      assumption
    · simp at hit
  · simp at hit

theorem checkedDecodedIndex_reads_checked {Link α : Type} [BEq Link]
    (verify : Link → Bytes → Bool) (file : File Link) (decoder : Decoder Link α)
    (cid : Link) : file.checkedDecodedIndex verify decoder cid =
      (file.checkedIndex verify cid).bind (decoder.parse? cid) := rfl

end Silmaril.Formats.Car

end
