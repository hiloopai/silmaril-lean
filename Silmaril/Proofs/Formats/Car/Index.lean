module

public import Silmaril.Formats.Car.Defs

public section

namespace Silmaril.Proofs.Formats.Car

open Silmaril.Formats.Car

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

theorem checkedIndex_eq_index {Link : Type} [BEq Link] [LawfulBEq Link]
    (verify : Link → Bytes → Bool) (file : File Link)
    (verified : file.blocksVerified verify = true) (cid : Link) :
    file.checkedIndex verify cid = file.index cid := by
  unfold File.checkedIndex
  split
  · rename_i bytes hit
    obtain ⟨block, found, rfl⟩ := Option.map_eq_some_iff.mp hit
    have same : block.cid = cid := by simpa using List.find?_some found
    have member := List.mem_of_find?_eq_some found
    have ok := List.all_eq_true.mp verified block member
    simp only [same] at ok
    simp [ok, hit]
  · rename_i miss
    exact miss.symm

theorem index_isSome_of_rootsPresent {Link : Type} [BEq Link] [LawfulBEq Link]
    (file : File Link) (present : file.rootsPresent = true) {root : Link}
    (member : root ∈ file.header.roots) : (file.index root).isSome := by
  have named := List.all_eq_true.mp present root member
  obtain ⟨block, inBlocks, same⟩ := List.any_eq_true.mp named
  unfold File.index
  rw [Option.isSome_map, List.find?_isSome]
  exact ⟨block, inBlocks, same⟩

end Silmaril.Proofs.Formats.Car
