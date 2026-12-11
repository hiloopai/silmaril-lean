module

public import Silmaril.Formats.Sqlite.File.Header.Paged.Defs
import Silmaril.Formats.Sqlite.File.Header.Count.Thms
import Silmaril.Formats.Sqlite.File.Header.Frame.Thms
import Silmaril.Formats.Sqlite.File.Header.Raw.Thms
import Silmaril.Formats.Sqlite.File.PageRead.Thms

public section
open Silmaril.Formats Silmaril.Formats.Sqlite.File Silmaril.Formats.Sqlite.File.Header
namespace Silmaril.Proofs.Formats.Sqlite.File.Header.Paged

universe u

theorem readFrom?_iff {α : Type u} [PageRead.ByteSource α] (src : α) (off : Nat) (h : Raw) :
    Raw.readFrom? src off = some h ↔
      ∀ i < 100, PageRead.ByteSource.byte? src (off + i) = h.encode[i]? := by
  have unpack (xs : List UInt8) : Raw.decode? xs.toByteArray = some h ↔ xs = h.bytes.toList := by
    rw [Raw.decode?_iff]
    constructor
    · intro e
      simpa [Bytes.toList, Raw.encode] using congrArg (fun b : ByteArray => b.data.toList) e
    · rintro rfl
      exact congrArg Bytes.data (Bytes.ofList_toList h.bytes)
  simp only [Raw.readFrom?, Option.bind_eq_bind, Option.bind_eq_some_iff, unpack,
    exists_eq_right, PageRead.readExact?_eq_some_iff, Bytes.length_toList, h.size, true_and]
  simp only [Raw.encode, Bytes.toList, PageRead.byteArray_byte_eq]

theorem readFrom?_isSome {α : Type u} [PageRead.ByteSource α] (src : α) (off : Nat) :
    (Raw.readFrom? src off).isSome ↔
      ∀ i < 100, (PageRead.ByteSource.byte? src (off + i)).isSome := by
  rw [← PageRead.readExact?_isSome_iff]
  unfold Raw.readFrom?
  cases e : PageRead.readExact? src off 100 with
  | none => simp
  | some xs =>
    have len := ((PageRead.readExact?_eq_some_iff _ _ _ _).mp e).1
    simp [Raw.decode?_isSome, len]

theorem read?_eq_readFrom? {V : Type u} [View.Ops V] (v : V) :
    Raw.read? v = if 100 ≤ View.extent v then
      @Raw.readFrom? V (View.byteSource V) v 0 else none := by
  simp only [Raw.read?, Raw.readFrom?, View.readExact?_prefix]
  split <;> simp_all; omega

theorem readPageOne?_iff (size : Nat) (read : PageRead) (h : Header) :
    readPageOne? size read = some h ↔ OnPageOne size read h := by
  unfold readPageOne? OnPageOne
  cases read 1 with
  | none => simp
  | some bs =>
    by_cases len : bs.length = size
    · cases e : parseHeader? (Bytes.ofList bs) <;> simp [len, e]; grind
    · simp [len]

theorem image_counts (image : Image)
    (h : image.header.Counts image.source.length image.pageCount image.physicalPageCount) :
    PageRead.HasCount image.pageRead image.pageCount ∧
    PageRead.HasCount (PageRead.Source.pages image.header.pageSize image.source)
      image.physicalPageCount := by
  have pos : 0 < image.header.pageSize := by
    have := h.1.2.2
    unfold usableSize at this
    omega
  have extent : image.source.length / image.header.pageSize = image.physicalPageCount := by
    rw [h.2.1, Nat.mul_div_cancel _ pos]
  refine ⟨image.pageRead_hasCount pos (extent ▸ h.2.2.2.2.1), ?_⟩
  rw [← extent]
  exact PageRead.dense_hasCount (dense_bytes image.source) pos

theorem readPageOne?_image {b : Bytes} {image : Image} (parsed : parse? b = some image) :
    readPageOne? image.header.pageSize image.pageRead = some image.header := by
  obtain ⟨rfl, header, counts⟩ := (parse?_counts_iff _ _).mp parsed
  have fits : 100 ≤ image.header.pageSize := by
    have := counts.1.2.2
    unfold usableSize at this
    omega
  have dom : 1 ≤ image.pageCount := counts.2.2.2.1
  obtain ⟨bs, e⟩ := Option.isSome_iff_exists.mp (((image_counts image counts).1 1).mpr ⟨by decide, dom⟩)
  apply (readPageOne?_iff _ _ _).mpr
  have phys := e
  rw [image.pageRead_eq, ite_eq_left dom] at phys
  obtain ⟨_, _, len, same⟩ := (PageRead.ofReader_eq_some_iff _ _ _ _).mp phys
  have big : 100 ≤ image.source.length := by
    have le := Nat.mul_le_mul_right image.header.pageSize (Nat.le_trans dom counts.2.2.2.2.1)
    rw [Nat.one_mul, ← counts.2.1] at le
    omega
  refine ⟨rfl, bs, e, len, ?_⟩
  rw [← header]
  apply parseHeader?_frame _ _ (by simp [len, fits]) big
  intro i hi
  have byte := same i (by omega)
  change image.source.data[(1-1)*image.header.pageSize+i]? = bs[i]? at byte
  simp only [Nat.sub_self, Nat.zero_mul, Nat.zero_add] at byte
  simp [View.ofBytes, View.get?, len, Nat.lt_of_lt_of_le hi fits, Nat.lt_of_lt_of_le hi big, byte]
  simp [Bytes.ofList, PageRead.byteArray_byte_eq]

theorem read?_project? (b : Bytes) :
    (Raw.read? (View.ofBytes b)).bind Raw.project? = parseHeader? b := by
  by_cases fits : 100 ≤ b.length
  · have viewFits : 100 ≤ View.extent (View.ofBytes b) := fits
    have present : (Raw.read? (View.ofBytes b)).isSome := by
      rw [read?_eq_readFrom?, ite_eq_left viewFits, readFrom?_isSome]
      intro i hi
      apply (dense_view _ _).mpr
      change 0 + i < b.length
      omega
    obtain ⟨raw, eq⟩ := Option.isSome_iff_exists.mp present
    rw [eq, Option.bind_some, Raw.project?_of_read? b raw eq]
  · have short : View.extent (View.ofBytes b) < 100 := Nat.lt_of_not_ge fits
    simp only [Raw.read?, parseHeader?, Header.read?, short, ↓reduceIte, Option.bind_none]

end Silmaril.Proofs.Formats.Sqlite.File.Header.Paged
