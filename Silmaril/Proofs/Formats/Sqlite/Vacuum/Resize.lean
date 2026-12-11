module

public import Silmaril.Formats.Sqlite.Vacuum.Resize.Prepare
import Silmaril.Formats.Sqlite.Vacuum.Clustered.Thms

public section
namespace Silmaril.Proofs.Formats.Sqlite.Vacuum.Resize

open Silmaril.Formats Silmaril.Formats.Sqlite
open Vacuum.Resize
variable {source : Bytes} {limits : BTree.Wire.Tree.Limits}
  {before : Vacuum.Clustered.Verified source limits} {opt : Vacuum.Options} {into? : Option String}

theorem allocation (req : Request before opt into?) :
    let h := target before
    h.largestRoot = 3 ∧ Vacuum.pageAddress h 2 = 3 ∧ h.usableSize = 1024 ∧ h.lockPage = 1048577 := by
  have hs : before.db.image.header.pageSize = 512 := req.old.2.1
  have hz : before.db.image.header.reserved = 0 := req.old.2.2.1
  have hc : before.db.objects.countP (fun o => o.tree?.isSome) = 1 := rfl
  simp [target, Vacuum.WholePlan.targetHeader, hc, Vacuum.pageAddress, File.Header.autoVacuum,
    File.Header.usableSize, File.Header.lockPage, hs, hz]

private theorem parsedLength {image : File.Image} (h : File.parse? source = some image) :
    source.length = image.physicalPageCount * image.header.pageSize := by
  unfold File.parse? at h
  cases hc : File.parseHeader? source <;> simp [hc] at h
  obtain ⟨hm, _, rfl⟩ := h
  exact (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hm)).symm

theorem frame (v : Vacuum.Clustered.Verified source limits) :
    let i := v.db.image
    source.length = i.pageCount * i.header.pageSize ∧ i.header.lockPage ∉ v.snapshot.claims.pages := by
  have h := v.snapshot.header
  simp only [Integrity.WholeImage.headerOk, Bool.and_eq_true, beq_iff_eq] at h
  have hc : v.db.image.pageCount = v.db.image.physicalPageCount := h.2
  exact ⟨hc ▸ parsedLength v.parsed, fun hm => v.owned.unreserved _ hm (.inl rfl)⟩

end Silmaril.Proofs.Formats.Sqlite.Vacuum.Resize
