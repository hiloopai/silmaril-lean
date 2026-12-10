module

public import Silmaril.Formats.Sqlite.File.Observation.Defs

public section

namespace Silmaril.Proofs.Formats.Sqlite.File.Observation

open CategoryTheory
open Silmaril.Formats
open Silmaril.Formats.Sqlite.File.Observation

namespace ObservableBytesProofs

variable {A B C : ObservableBytes}

theorem snapshotList_length (A : ObservableBytes) (x : A.Carrier) :
    (A.snapshotList x).length = A.logicalLen x := by
  simp [ObservableBytes.snapshotList]

theorem snapshotList_get? (A : ObservableBytes) (x : A.Carrier) (i : Nat) :
    (A.snapshotList x)[i]? = A.byte? x i := by
  by_cases h : i < A.logicalLen x
  · obtain ⟨b, hb⟩ := A.byte?_in x i h
    simp [ObservableBytes.snapshotList, h, hb]
  · have hout : A.logicalLen x ≤ i := Nat.le_of_not_gt h
    have hlen : (A.snapshotList x).length ≤ i := by
      simp [ObservableBytes.snapshotList, hout]
    rw [List.getElem?_eq_none hlen, A.byte?_out x i hout]

theorem snapshotBytes_length (A : ObservableBytes) (x : A.Carrier) :
    (A.snapshotBytes x).length = A.logicalLen x := by
  simp [ObservableBytes.snapshotBytes, ObservableBytes.snapshotList, Bytes.length_ofList]

theorem snapshotBytes_get? (A : ObservableBytes) (x : A.Carrier) (i : Nat) :
    (A.snapshotBytes x).toList[i]? = A.byte? x i := by
  simp [ObservableBytes.snapshotBytes, Bytes.toList_ofList, snapshotList_get?]

theorem ObsEq_refl (A : ObservableBytes) (x : A.Carrier) : A.ObsEq x x :=
  ⟨rfl, fun _ => rfl⟩

theorem ObsEq_symm {A : ObservableBytes} {x y : A.Carrier} (h : A.ObsEq x y) : A.ObsEq y x :=
  ⟨h.1.symm, fun i => (h.2 i).symm⟩

theorem ObsEq_trans {A : ObservableBytes} {x y z : A.Carrier}
    (hxy : A.ObsEq x y) (hyz : A.ObsEq y z) : A.ObsEq x z :=
  ⟨hxy.1.trans hyz.1, fun i => (hxy.2 i).trans (hyz.2 i)⟩

theorem Hom_preserves_obsEq (f : A ⟶ B) {x y : A.Carrier} (h : A.ObsEq x y) :
    B.ObsEq (f.map x) (f.map y) :=
  ⟨by rw [f.logicalLen_eq, f.logicalLen_eq, h.1],
   fun i => by rw [f.byte_eq, f.byte_eq, h.2 i]⟩

theorem toBytesHom_unique (f : A ⟶ ObservableBytes.bytesModel) : f = ObservableBytes.toBytesHom A := by
  apply ObservableBytes.Hom.ext
  funext x
  apply Bytes.ext
  apply List.ext_getElem?
  intro i
  calc
    (f.map x).toList[i]? = A.byte? x i := f.byte_eq x i
    _ = (A.snapshotBytes x).toList[i]? := (snapshotBytes_get? A x i).symm

theorem bytesModel_isTerminal (A : ObservableBytes) : ∃! _f : A ⟶ ObservableBytes.bytesModel, True :=
  ⟨ObservableBytes.toBytesHom A, trivial, by
    intro f _
    exact toBytesHom_unique f⟩

theorem readSlice?_eq_some_of_le {A : ObservableBytes} (x : A.Carrier) {offset count : Nat}
    (h : offset + count ≤ A.logicalLen x) :
    A.readSlice? x offset count =
      some ((List.range count).map fun i => (A.byte? x (offset + i)).getD 0) := by
  simp [ObservableBytes.readSlice?, h]

theorem readSlice?_eq_none_of_not_le {A : ObservableBytes} (x : A.Carrier) {offset count : Nat}
    (h : ¬ offset + count ≤ A.logicalLen x) :
    A.readSlice? x offset count = none := by
  simp [ObservableBytes.readSlice?, h]

theorem readSlice?_hom (f : A ⟶ B) (x : A.Carrier) (offset count : Nat) :
    B.readSlice? (f.map x) offset count = A.readSlice? x offset count := by
  unfold ObservableBytes.readSlice?
  rw [f.logicalLen_eq]
  by_cases h : offset + count ≤ A.logicalLen x
  · simp [h, f.byte_eq]
  · simp [h]

theorem readBE?_hom (f : A ⟶ B) (x : A.Carrier) (offset width : Nat) :
    B.readBE? (f.map x) offset width = A.readBE? x offset width := by
  simp [ObservableBytes.readBE?, f.byte_eq]

theorem readLE?_hom (f : A ⟶ B) (x : A.Carrier) (offset width : Nat) :
    B.readLE? (f.map x) offset width = A.readLE? x offset width := by
  simp [ObservableBytes.readLE?, f.byte_eq]

theorem readSlice?_congr {A : ObservableBytes} {x y : A.Carrier} (h : A.ObsEq x y)
    (offset count : Nat) :
    A.readSlice? x offset count = A.readSlice? y offset count := by
  unfold ObservableBytes.readSlice?
  rw [h.1]
  by_cases hb : offset + count ≤ A.logicalLen y
  · simp [hb, h.2]
  · simp [hb]

theorem readBE?_congr {A : ObservableBytes} {x y : A.Carrier} (h : A.ObsEq x y)
    (offset width : Nat) :
    A.readBE? x offset width = A.readBE? y offset width := by
  simp [ObservableBytes.readBE?, h.2]

theorem readLE?_congr {A : ObservableBytes} {x y : A.Carrier} (h : A.ObsEq x y)
    (offset width : Nat) :
    A.readLE? x offset width = A.readLE? y offset width := by
  simp [ObservableBytes.readLE?, h.2]

theorem readBtreePageKind?_hom (f : A ⟶ B) (x : A.Carrier) (pageOne : Bool) :
    B.readBtreePageKind? (f.map x) pageOne = A.readBtreePageKind? x pageOne := by
  simp [ObservableBytes.readBtreePageKind?, f.byte_eq]

theorem readBtreePageKind?_congr {A : ObservableBytes} {x y : A.Carrier} (h : A.ObsEq x y)
    (pageOne : Bool) :
    A.readBtreePageKind? x pageOne = A.readBtreePageKind? y pageOne := by
  simp [ObservableBytes.readBtreePageKind?, h.2]

theorem readBtreePageKind?_some_bounds {A : ObservableBytes} {x : A.Carrier} {pageOne : Bool}
    {kind : ObservableBytes.BtreePageKind} (h : A.readBtreePageKind? x pageOne = some kind) :
    ObservableBytes.btreeHeaderOffset pageOne < A.logicalLen x := by
  unfold ObservableBytes.readBtreePageKind? at h
  cases hr : A.byte? x (ObservableBytes.btreeHeaderOffset pageOne) with
  | none => simp [hr] at h
  | some b =>
      by_contra hout
      have out : A.logicalLen x ≤ ObservableBytes.btreeHeaderOffset pageOne := Nat.le_of_not_gt hout
      have noneRead := A.byte?_out x (ObservableBytes.btreeHeaderOffset pageOne) out
      rw [hr] at noneRead
      contradiction

theorem readPagePointer?_hom (f : A ⟶ B) (x : A.Carrier) (offset : Nat) :
    B.readPagePointer? (f.map x) offset = A.readPagePointer? x offset := by
  exact readBE?_hom f x offset 4

theorem readPagePointer?_congr {A : ObservableBytes} {x y : A.Carrier} (h : A.ObsEq x y)
    (offset : Nat) :
    A.readPagePointer? x offset = A.readPagePointer? y offset := by
  exact readBE?_congr h offset 4

theorem ofPageLike_readBE?_snapshotBytes (P : Type) (n : Nat) [Silmaril.PageLike P n]
    (p : P) (offset width : Nat) :
    ObservableBytes.bytesModel.readBE? ((ObservableBytes.ofPageLike P n).snapshotBytes p) offset width =
      (ObservableBytes.ofPageLike P n).readBE? p offset width := by
  exact readBE?_hom (ObservableBytes.toBytesHom (ObservableBytes.ofPageLike P n)) p offset width

theorem kernelNat512_readPagePointer?_snapshotBytes (p : Silmaril.KBytesPage 512)
    (offset : Nat) :
    ObservableBytes.bytesModel.readPagePointer? (ObservableBytes.kernelNat512Model.snapshotBytes p) offset =
      ObservableBytes.kernelNat512Model.readPagePointer? p offset := by
  exact readPagePointer?_hom (ObservableBytes.toBytesHom ObservableBytes.kernelNat512Model) p offset

namespace FixedBytesProofs

variable {n : Nat} {A F : ObservableBytes.FixedBytes n}

theorem toFnHom_unique (f : A ⟶ ObservableBytes.FixedBytes.fn n) :
    f = ObservableBytes.FixedBytes.toFnHom A := by
  apply ObservableBytes.FixedBytes.Hom.ext
  funext x i
  exact f.byte_eq x i

theorem fn_isTerminal (A : ObservableBytes.FixedBytes n) :
    ∃! _f : A ⟶ ObservableBytes.FixedBytes.fn n, True :=
  ⟨ObservableBytes.FixedBytes.toFnHom A, trivial, by
    intro f _
    exact toFnHom_unique f⟩

theorem toCanonicalHom_unique (c : ObservableBytes.FixedBytes.Canonical F) (f : A ⟶ F) :
    f = ObservableBytes.FixedBytes.toCanonicalHom A F c := by
  apply ObservableBytes.FixedBytes.Hom.ext
  funext x
  apply c.ext
  intro i
  calc
    F.byte (f.map x) i = A.byte x i := f.byte_eq x i
    _ = F.byte (c.repr (fun i => A.byte x i)) i :=
        (c.byte_repr (fun i => A.byte x i) i).symm

theorem canonical_isTerminal (c : ObservableBytes.FixedBytes.Canonical F) (A : ObservableBytes.FixedBytes n) :
    ∃! _f : A ⟶ F, True :=
  ⟨ObservableBytes.FixedBytes.toCanonicalHom A F c, trivial, by
    intro f _
    exact toCanonicalHom_unique c f⟩

theorem kernelNat512_isTerminal_of_canonical
    (c : ObservableBytes.FixedBytes.Canonical ObservableBytes.FixedBytes.kernelNat512)
    (A : ObservableBytes.FixedBytes 512) :
    ∃! _f : A ⟶ ObservableBytes.FixedBytes.kernelNat512, True :=
  canonical_isTerminal c A

end FixedBytesProofs

end ObservableBytesProofs

end Silmaril.Proofs.Formats.Sqlite.File.Observation
