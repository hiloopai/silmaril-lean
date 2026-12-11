module

public import Silmaril.Formats.Sqlite.File.Freelist.Chain.Defs
import Silmaril.Proofs.Formats.Sqlite.File.Freelist.Chain.Walk

public section
namespace Silmaril.Formats.Sqlite.File

open Freelist

theorem freelist?_iff (image : Image) (fl : Freelist)
    (room : 8 ≤ image.header.usableSize) (bound : image.header.freelistCount ≤ image.pageCount) :
    freelist? image = some fl ↔
      Valid (FreelistTrunk.At image) image.header.freelistTrunk image.header.freelistCount fl :=
  Silmaril.Proofs.Formats.Sqlite.File.Freelist.Chain.freelist?_iff image fl room bound

theorem freelist?_iff_of_parse? (source : Bytes) (image : Image) (fl : Freelist)
    (h : parse? source = some image) :
    freelist? image = some fl ↔
      Valid (FreelistTrunk.At image) image.header.freelistTrunk image.header.freelistCount fl :=
  Silmaril.Proofs.Formats.Sqlite.File.Freelist.Chain.freelist?_iff_of_parse? source image fl h

theorem Freelist.Chain.eligible (image : Image) {n : Nat} {fl : Freelist}
    (chain : Chain (FreelistTrunk.At image) n fl) :
    ∀ p ∈ fl.members, FreelistTrunk.Eligible image.header image.pageCount p :=
  Silmaril.Proofs.Formats.Sqlite.File.Freelist.Chain.eligible image chain

namespace Freelist

@[simp] theorem mem_members (fl : Freelist) (p : Nat) :
    p ∈ fl.members ↔ p ∈ fl.trunks ∨ p ∈ fl.leaves :=
  List.mem_append

theorem Valid.roles {atTrunk : Nat → FreelistTrunk → Prop} {first count : Nat} {fl : Freelist}
    (h : Valid atTrunk first count fl) :
    fl.trunks.Nodup ∧ fl.leaves.Nodup ∧ ∀ p ∈ fl.trunks, p ∉ fl.leaves := by
  obtain ⟨trunks, leaves, disjoint⟩ := List.nodup_append.mp h.2.1
  exact ⟨trunks, leaves, fun p ht hl => disjoint p ht p hl rfl⟩

theorem Valid.empty_iff {atTrunk : Nat → FreelistTrunk → Prop} {first count : Nat} {fl : Freelist}
    (h : Valid atTrunk first count fl) : first = 0 ↔ count = 0 := by
  obtain ⟨chain, _, rfl⟩ := h
  cases chain <;> simp_all [pages, prepend]

end Freelist
end Silmaril.Formats.Sqlite.File
