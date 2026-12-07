module

public import Silmaril.Formats.Car.Defs
import Silmaril.Proofs.Formats.Car.Index

@[expose] public section

namespace Silmaril.Formats.Car

/-- Lookup-time filtering returns only blocks that verify. -/
theorem checkedIndex_verified {Link : Type} [BEq Link] (verify : Link → Bytes → Bool)
    (file : File Link) : IndexVerified verify (file.checkedIndex verify) :=
  Proofs.Formats.Car.checkedIndex_verified verify file

theorem checkedDecodedIndex_reads_checked {Link α : Type} [BEq Link]
    (verify : Link → Bytes → Bool) (file : File Link) (decoder : Decoder Link α)
    (cid : Link) : file.checkedDecodedIndex verify decoder cid =
      (file.checkedIndex verify cid).bind (decoder.parse? cid) := rfl

/-- After whole-file verification, lookup-time filtering removes nothing. -/
theorem checkedIndex_eq_index {Link : Type} [BEq Link] [LawfulBEq Link]
    (verify : Link → Bytes → Bool) (file : File Link)
    (verified : file.blocksVerified verify = true) (cid : Link) :
    file.checkedIndex verify cid = file.index cid :=
  Proofs.Formats.Car.checkedIndex_eq_index verify file verified cid

/-- The root-presence validator makes every root resolvable in the unverified index. -/
theorem index_isSome_of_rootsPresent {Link : Type} [BEq Link] [LawfulBEq Link]
    (file : File Link) (present : file.rootsPresent = true) {root : Link}
    (member : root ∈ file.header.roots) : (file.index root).isSome :=
  Proofs.Formats.Car.index_isSome_of_rootsPresent file present member

/-- A rendered header parses. -/
theorem Header.render?_parses {Link : Type} (format : Format Link) (header : Header Link)
    {bytes : Bytes} (rendered : header.render? format = some bytes) :
    (Header.parse? format bytes).isSome := by
  simp only [Header.render?] at rendered
  split at rendered
  · rename_i parsed; cases rendered; exact parsed
  · cases rendered

end Silmaril.Formats.Car

end
