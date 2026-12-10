module

public import Silmaril.Formats.Sqlite.File.Observation.Defs

public section

namespace Silmaril.Proofs.Formats.Sqlite.File.Observation

open CategoryTheory
open Silmaril.Formats
open Silmaril.Formats.Sqlite.File.Observation

namespace PageImplProofs

variable {A B C : PageImpl}

theorem snapshotList_length (A : PageImpl) (x : A.Carrier) :
    (A.snapshotList x).length = A.extent x := by
  simp [PageImpl.snapshotList]

theorem snapshotList_get? (A : PageImpl) (x : A.Carrier) (i : Nat) :
    (A.snapshotList x)[i]? = A.read? x i := by
  by_cases h : i < A.extent x
  · obtain ⟨b, hb⟩ := A.read?_in x i h
    simp [PageImpl.snapshotList, h, hb]
  · have hout : A.extent x ≤ i := Nat.le_of_not_gt h
    have hlen : (A.snapshotList x).length ≤ i := by
      simp [PageImpl.snapshotList, hout]
    rw [List.getElem?_eq_none hlen, A.read?_out x i hout]

theorem snapshotBytes_length (A : PageImpl) (x : A.Carrier) :
    (A.snapshotBytes x).length = A.extent x := by
  simp [PageImpl.snapshotBytes, PageImpl.snapshotList, Bytes.length_ofList]

theorem snapshotBytes_get? (A : PageImpl) (x : A.Carrier) (i : Nat) :
    (A.snapshotBytes x).toList[i]? = A.read? x i := by
  simp [PageImpl.snapshotBytes, Bytes.toList_ofList, snapshotList_get?]

theorem ObsEq_refl (A : PageImpl) (x : A.Carrier) : A.ObsEq x x :=
  ⟨rfl, fun _ => rfl⟩

theorem ObsEq_symm {A : PageImpl} {x y : A.Carrier} (h : A.ObsEq x y) : A.ObsEq y x :=
  ⟨h.1.symm, fun i => (h.2 i).symm⟩

theorem ObsEq_trans {A : PageImpl} {x y z : A.Carrier}
    (hxy : A.ObsEq x y) (hyz : A.ObsEq y z) : A.ObsEq x z :=
  ⟨hxy.1.trans hyz.1, fun i => (hxy.2 i).trans (hyz.2 i)⟩

theorem Hom_preserves_obsEq (f : A ⟶ B) {x y : A.Carrier} (h : A.ObsEq x y) :
    B.ObsEq (f.map x) (f.map y) :=
  ⟨by rw [f.extent_eq, f.extent_eq, h.1],
   fun i => by rw [f.read_eq, f.read_eq, h.2 i]⟩

theorem toBytesHom_unique (f : A ⟶ PageImpl.bytesImpl) : f = PageImpl.toBytesHom A := by
  apply PageImpl.Hom.ext
  funext x
  apply Bytes.ext
  apply List.ext_getElem?
  intro i
  calc
    (f.map x).toList[i]? = A.read? x i := f.read_eq x i
    _ = (A.snapshotBytes x).toList[i]? := (snapshotBytes_get? A x i).symm

theorem bytesImpl_isTerminal (A : PageImpl) : ∃! _f : A ⟶ PageImpl.bytesImpl, True :=
  ⟨PageImpl.toBytesHom A, trivial, by
    intro f _
    exact toBytesHom_unique f⟩

theorem readSlice?_eq_some_of_le {A : PageImpl} (x : A.Carrier) {offset count : Nat}
    (h : offset + count ≤ A.extent x) :
    A.readSlice? x offset count =
      some ((List.range count).map fun i => (A.read? x (offset + i)).getD 0) := by
  simp [PageImpl.readSlice?, h]

theorem readSlice?_eq_none_of_not_le {A : PageImpl} (x : A.Carrier) {offset count : Nat}
    (h : ¬ offset + count ≤ A.extent x) :
    A.readSlice? x offset count = none := by
  simp [PageImpl.readSlice?, h]

theorem readSlice?_hom (f : A ⟶ B) (x : A.Carrier) (offset count : Nat) :
    B.readSlice? (f.map x) offset count = A.readSlice? x offset count := by
  unfold PageImpl.readSlice?
  rw [f.extent_eq]
  by_cases h : offset + count ≤ A.extent x
  · simp [h, f.read_eq]
  · simp [h]

theorem readBE?_hom (f : A ⟶ B) (x : A.Carrier) (offset width : Nat) :
    B.readBE? (f.map x) offset width = A.readBE? x offset width := by
  simp [PageImpl.readBE?, f.read_eq]

theorem readLE?_hom (f : A ⟶ B) (x : A.Carrier) (offset width : Nat) :
    B.readLE? (f.map x) offset width = A.readLE? x offset width := by
  simp [PageImpl.readLE?, f.read_eq]

theorem readSlice?_congr {A : PageImpl} {x y : A.Carrier} (h : A.ObsEq x y)
    (offset count : Nat) :
    A.readSlice? x offset count = A.readSlice? y offset count := by
  unfold PageImpl.readSlice?
  rw [h.1]
  by_cases hb : offset + count ≤ A.extent y
  · simp [hb, h.2]
  · simp [hb]

theorem readBE?_congr {A : PageImpl} {x y : A.Carrier} (h : A.ObsEq x y)
    (offset width : Nat) :
    A.readBE? x offset width = A.readBE? y offset width := by
  simp [PageImpl.readBE?, h.2]

theorem readLE?_congr {A : PageImpl} {x y : A.Carrier} (h : A.ObsEq x y)
    (offset width : Nat) :
    A.readLE? x offset width = A.readLE? y offset width := by
  simp [PageImpl.readLE?, h.2]

theorem readBtreePageKind?_hom (f : A ⟶ B) (x : A.Carrier) (pageOne : Bool) :
    B.readBtreePageKind? (f.map x) pageOne = A.readBtreePageKind? x pageOne := by
  simp [PageImpl.readBtreePageKind?, f.read_eq]

theorem readBtreePageKind?_congr {A : PageImpl} {x y : A.Carrier} (h : A.ObsEq x y)
    (pageOne : Bool) :
    A.readBtreePageKind? x pageOne = A.readBtreePageKind? y pageOne := by
  simp [PageImpl.readBtreePageKind?, h.2]

theorem readBtreePageKind?_some_bounds {A : PageImpl} {x : A.Carrier} {pageOne : Bool}
    {kind : PageImpl.BtreePageKind} (h : A.readBtreePageKind? x pageOne = some kind) :
    PageImpl.btreeHeaderOffset pageOne < A.extent x := by
  unfold PageImpl.readBtreePageKind? at h
  cases hr : A.read? x (PageImpl.btreeHeaderOffset pageOne) with
  | none => simp [hr] at h
  | some b =>
      by_contra hout
      have out : A.extent x ≤ PageImpl.btreeHeaderOffset pageOne := Nat.le_of_not_gt hout
      have noneRead := A.read?_out x (PageImpl.btreeHeaderOffset pageOne) out
      rw [hr] at noneRead
      contradiction

theorem readPagePointer?_hom (f : A ⟶ B) (x : A.Carrier) (offset : Nat) :
    B.readPagePointer? (f.map x) offset = A.readPagePointer? x offset := by
  exact readBE?_hom f x offset 4

theorem readPagePointer?_congr {A : PageImpl} {x y : A.Carrier} (h : A.ObsEq x y)
    (offset : Nat) :
    A.readPagePointer? x offset = A.readPagePointer? y offset := by
  exact readBE?_congr h offset 4

theorem ofPageLike_readBE?_snapshotBytes (P : Type) (n : Nat) [Silmaril.PageLike P n]
    (p : P) (offset width : Nat) :
    PageImpl.bytesImpl.readBE? ((PageImpl.ofPageLike P n).snapshotBytes p) offset width =
      (PageImpl.ofPageLike P n).readBE? p offset width := by
  exact readBE?_hom (PageImpl.toBytesHom (PageImpl.ofPageLike P n)) p offset width

theorem kernelNat512_readPagePointer?_snapshotBytes (p : Silmaril.KBytesPage 512)
    (offset : Nat) :
    PageImpl.bytesImpl.readPagePointer? (PageImpl.kernelNat512Impl.snapshotBytes p) offset =
      PageImpl.kernelNat512Impl.readPagePointer? p offset := by
  exact readPagePointer?_hom (PageImpl.toBytesHom PageImpl.kernelNat512Impl) p offset

namespace FixedImplProofs

variable {n : Nat} {A F : PageImpl.FixedImpl n}

theorem toFnHom_unique (f : A ⟶ PageImpl.FixedImpl.fn n) :
    f = PageImpl.FixedImpl.toFnHom A := by
  apply PageImpl.FixedImpl.Hom.ext
  funext x i
  exact f.read_eq x i

theorem fn_isTerminal (A : PageImpl.FixedImpl n) :
    ∃! _f : A ⟶ PageImpl.FixedImpl.fn n, True :=
  ⟨PageImpl.FixedImpl.toFnHom A, trivial, by
    intro f _
    exact toFnHom_unique f⟩

theorem toCanonicalHom_unique (c : PageImpl.FixedImpl.Canonical F) (f : A ⟶ F) :
    f = PageImpl.FixedImpl.toCanonicalHom A F c := by
  apply PageImpl.FixedImpl.Hom.ext
  funext x
  apply c.ext
  intro i
  calc
    F.read (f.map x) i = A.read x i := f.read_eq x i
    _ = F.read (c.repr (fun i => A.read x i)) i :=
        (c.read_repr (fun i => A.read x i) i).symm

theorem canonical_isTerminal (c : PageImpl.FixedImpl.Canonical F) (A : PageImpl.FixedImpl n) :
    ∃! _f : A ⟶ F, True :=
  ⟨PageImpl.FixedImpl.toCanonicalHom A F c, trivial, by
    intro f _
    exact toCanonicalHom_unique c f⟩

theorem kernelNat512_isTerminal_of_canonical
    (c : PageImpl.FixedImpl.Canonical PageImpl.FixedImpl.kernelNat512)
    (A : PageImpl.FixedImpl 512) :
    ∃! _f : A ⟶ PageImpl.FixedImpl.kernelNat512, True :=
  canonical_isTerminal c A

end FixedImplProofs

end PageImplProofs

end Silmaril.Proofs.Formats.Sqlite.File.Observation
