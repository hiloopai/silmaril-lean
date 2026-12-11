module

public import Silmaril.Formats.Sqlite.File.Header.Count.Defs
import Silmaril.Proofs.Formats.Sqlite.File.Header.Count.Extent

public section
namespace Silmaril.Formats.Sqlite.File

universe u

theorem Header.ValidGeometry.reserved_le {h : Header} (hg : h.ValidGeometry) :
    h.reserved ≤ h.pageSize := by
  have := hg.2.2
  unfold Header.usableSize at this
  omega

theorem Header.inHeaderCount?_iff (h : Header) (n : Nat) :
    h.inHeaderCount? = some n ↔
      h.rawPageCount ≠ 0 ∧ h.changeCounter = h.versionValidFor ∧ n = h.rawPageCount := by
  simp [Header.inHeaderCount?, Header.pageCountValid]
  grind

theorem Header.effectiveCount_eq (h : Header) (physical : Nat) :
    h.effectiveCount physical = h.inHeaderCount?.getD physical := by
  unfold Header.effectiveCount Header.inHeaderCount?
  split <;> rfl

theorem Header.read?_geometry {V : Type u} [View.Ops V] (v : V) (h : Header)
    (e : Header.read? v = some h) : h.ValidGeometry :=
  Silmaril.Proofs.Formats.Sqlite.File.Header.Count.read?_geometry v h e

theorem Header.counts?_iff (h : Header) (extent logical physical : Nat) :
    h.counts? extent = some (logical, physical) ↔ h.Counts extent logical physical :=
  Silmaril.Proofs.Formats.Sqlite.File.Header.Count.counts?_iff h extent logical physical

theorem parse?_counts_iff (b : Bytes) (image : Image) :
    parse? b = some image ↔
      b = image.source ∧ parseHeader? b = some image.header ∧
        image.header.Counts b.length image.pageCount image.physicalPageCount :=
  Silmaril.Proofs.Formats.Sqlite.File.Header.Count.parse?_iff b image

theorem Header.read?_fixed {V : Type u} [View.Ops V] (v : V) (h : Header)
    (parsed : Header.read? v = some h) :
    (∀ i < 16, View.byte? v i = headerMagic[i]?) ∧
      View.readBE? v 21 3 = some (64 * 65536 + 32 * 256 + 32) :=
  Silmaril.Proofs.Formats.Sqlite.File.Header.Count.read?_fixed v h parsed

theorem Header.read?_fields {V : Type u} [View.Ops V] (v : V) (h : Header)
    (e : Header.read? v = some h) :
    (View.readBE? v 16 2).map (fun n => if n = 1 then 65536 else n) = some h.pageSize ∧
    View.readBE? v 20 1 = some h.reserved ∧ View.readBE? v 24 4 = some h.changeCounter ∧
    View.readBE? v 28 4 = some h.rawPageCount ∧ View.readBE? v 32 4 = some h.freelistTrunk ∧
    View.readBE? v 36 4 = some h.freelistCount ∧ View.readBE? v 92 4 = some h.versionValidFor :=
  Silmaril.Proofs.Formats.Sqlite.File.Header.Count.read?_fields v h e

theorem Image.page?_isSome (image : Image)
    (counts : image.header.Counts image.source.length image.pageCount image.physicalPageCount)
    (number : Nat) : (image.page? number).isSome ↔ 0 < number ∧ number ≤ image.pageCount :=
  Silmaril.Proofs.Formats.Sqlite.File.Header.Count.page?_isSome image counts number

end Silmaril.Formats.Sqlite.File
