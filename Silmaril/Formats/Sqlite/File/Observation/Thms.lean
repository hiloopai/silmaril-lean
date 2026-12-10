module

public import Silmaril.Formats.Sqlite.File.Observation.Defs
import Silmaril.Proofs.Formats.Sqlite.File.Observation

/-!
# Theorems for observable SQLite page implementations

The statements here keep representation equality separate from byte observation.
`bytesModel` is terminal because `Bytes` has a canonical list/`ByteArray` normal
form.  Other page/tree backends get transport theorems immediately, and get
terminality only from explicit `FixedBytes.Canonical` hypotheses (or a future
observational quotient).
-/

public section

namespace Silmaril.Formats.Sqlite.File.Observation

open CategoryTheory
open Silmaril.Formats
open Silmaril.Formats.Sqlite.File

namespace ViewHom

/-- Production big-endian reads transport across observation-preserving view morphisms. -/
theorem readBE? {V W : Type} [View.Ops V] [View.Ops W]
    (f : ViewHom V W) (view : V) (offset width : Nat) :
    View.readBE? (f.map view) offset width = View.readBE? view offset width := by
  simp [View.readBE?, View.byte?, f.byte_eq]

/-- Production little-endian reads transport across observation-preserving view morphisms. -/
theorem readLE? {V W : Type} [View.Ops V] [View.Ops W]
    (f : ViewHom V W) (view : V) (offset width : Nat) :
    View.readLE? (f.map view) offset width = View.readLE? view offset width := by
  simp [View.readLE?, View.byte?, f.byte_eq]

/-- Production SQLite header decoding is independent of the view implementation under an
observation-preserving view morphism. -/
theorem headerRead? {V W : Type} [View.Ops V] [View.Ops W]
    (f : ViewHom V W) (view : V) :
    Header.read? (f.map view) = Header.read? view := by
  unfold Header.read? View.readBE? View.byte? View.extent
  rw [f.extent_eq]
  simp [f.byte_eq]

/-- Pointwise form of header transport, useful before a concrete backend adapter is fixed. -/
theorem headerRead?_eq_of_byte {V W : Type} [View.Ops V] [View.Ops W]
    (v : V) (w : W)
    (hExtent : View.Ops.extent v = View.Ops.extent w)
    (hByte : ∀ i, View.Ops.byte? v i = View.Ops.byte? w i) :
    Header.read? v = Header.read? w := by
  unfold Header.read? View.readBE? View.byte? View.extent
  rw [hExtent]
  simp [hByte]

end ViewHom

namespace ObservableBytes

theorem snapshotList_length (A : ObservableBytes) (x : A.Carrier) :
    (A.snapshotList x).length = A.logicalLen x :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.ObservableBytesProofs.snapshotList_length A x

theorem snapshotList_get? (A : ObservableBytes) (x : A.Carrier) (i : Nat) :
    (A.snapshotList x)[i]? = A.byte? x i :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.ObservableBytesProofs.snapshotList_get? A x i

theorem snapshotBytes_length (A : ObservableBytes) (x : A.Carrier) :
    (A.snapshotBytes x).length = A.logicalLen x :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.ObservableBytesProofs.snapshotBytes_length A x

theorem snapshotBytes_get? (A : ObservableBytes) (x : A.Carrier) (i : Nat) :
    (A.snapshotBytes x).toList[i]? = A.byte? x i :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.ObservableBytesProofs.snapshotBytes_get? A x i

theorem ObsEq.refl (A : ObservableBytes) (x : A.Carrier) : A.ObsEq x x :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.ObservableBytesProofs.ObsEq_refl A x

theorem ObsEq.symm {A : ObservableBytes} {x y : A.Carrier} (h : A.ObsEq x y) : A.ObsEq y x :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.ObservableBytesProofs.ObsEq_symm h

theorem ObsEq.trans {A : ObservableBytes} {x y z : A.Carrier}
    (hxy : A.ObsEq x y) (hyz : A.ObsEq y z) : A.ObsEq x z :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.ObservableBytesProofs.ObsEq_trans hxy hyz

theorem Hom.preserves_obsEq {A B : ObservableBytes} (f : A ⟶ B) {x y : A.Carrier}
    (h : A.ObsEq x y) : B.ObsEq (f.map x) (f.map y) :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.ObservableBytesProofs.Hom_preserves_obsEq f h

/-- `bytesModel` is terminal: every lawful implementation has the unique
observation-preserving map to the canonical `ByteArray`-backed byte string. -/
theorem toBytesHom_unique {A : ObservableBytes} (f : A ⟶ bytesModel) : f = toBytesHom A :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.ObservableBytesProofs.toBytesHom_unique f

theorem bytesModel_isTerminal (A : ObservableBytes) : ∃! _f : A ⟶ bytesModel, True :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.ObservableBytesProofs.bytesModel_isTerminal A

theorem readSlice?_eq_some_of_le {A : ObservableBytes} (x : A.Carrier) {offset count : Nat}
    (h : offset + count ≤ A.logicalLen x) :
    A.readSlice? x offset count =
      some ((List.range count).map fun i => (A.byte? x (offset + i)).getD 0) :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.ObservableBytesProofs.readSlice?_eq_some_of_le x h

theorem readSlice?_eq_none_of_not_le {A : ObservableBytes} (x : A.Carrier) {offset count : Nat}
    (h : ¬ offset + count ≤ A.logicalLen x) : A.readSlice? x offset count = none :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.ObservableBytesProofs.readSlice?_eq_none_of_not_le x h

theorem readSlice?_hom {A B : ObservableBytes} (f : A ⟶ B) (x : A.Carrier)
    (offset count : Nat) :
    B.readSlice? (f.map x) offset count = A.readSlice? x offset count :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.ObservableBytesProofs.readSlice?_hom f x offset count

theorem readBE?_hom {A B : ObservableBytes} (f : A ⟶ B) (x : A.Carrier)
    (offset width : Nat) : B.readBE? (f.map x) offset width = A.readBE? x offset width :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.ObservableBytesProofs.readBE?_hom f x offset width

theorem readLE?_hom {A B : ObservableBytes} (f : A ⟶ B) (x : A.Carrier)
    (offset width : Nat) : B.readLE? (f.map x) offset width = A.readLE? x offset width :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.ObservableBytesProofs.readLE?_hom f x offset width

theorem readSlice?_congr {A : ObservableBytes} {x y : A.Carrier} (h : A.ObsEq x y)
    (offset count : Nat) : A.readSlice? x offset count = A.readSlice? y offset count :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.ObservableBytesProofs.readSlice?_congr h offset count

theorem readBE?_congr {A : ObservableBytes} {x y : A.Carrier} (h : A.ObsEq x y)
    (offset width : Nat) : A.readBE? x offset width = A.readBE? y offset width :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.ObservableBytesProofs.readBE?_congr h offset width

theorem readLE?_congr {A : ObservableBytes} {x y : A.Carrier} (h : A.ObsEq x y)
    (offset width : Nat) : A.readLE? x offset width = A.readLE? y offset width :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.ObservableBytesProofs.readLE?_congr h offset width

theorem readBtreePageKind?_hom {A B : ObservableBytes} (f : A ⟶ B) (x : A.Carrier)
    (pageOne : Bool) :
    B.readBtreePageKind? (f.map x) pageOne = A.readBtreePageKind? x pageOne :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.ObservableBytesProofs.readBtreePageKind?_hom f x pageOne

theorem readBtreePageKind?_congr {A : ObservableBytes} {x y : A.Carrier} (h : A.ObsEq x y)
    (pageOne : Bool) : A.readBtreePageKind? x pageOne = A.readBtreePageKind? y pageOne :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.ObservableBytesProofs.readBtreePageKind?_congr h pageOne

theorem readBtreePageKind?_some_bounds {A : ObservableBytes} {x : A.Carrier} {pageOne : Bool}
    {kind : BtreePageKind} (h : A.readBtreePageKind? x pageOne = some kind) :
    btreeHeaderOffset pageOne < A.logicalLen x :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.ObservableBytesProofs.readBtreePageKind?_some_bounds h

theorem readPagePointer?_hom {A B : ObservableBytes} (f : A ⟶ B) (x : A.Carrier)
    (offset : Nat) : B.readPagePointer? (f.map x) offset = A.readPagePointer? x offset :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.ObservableBytesProofs.readPagePointer?_hom f x offset

theorem readPagePointer?_congr {A : ObservableBytes} {x y : A.Carrier} (h : A.ObsEq x y)
    (offset : Nat) : A.readPagePointer? x offset = A.readPagePointer? y offset :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.ObservableBytesProofs.readPagePointer?_congr h offset

/-- Any `PageLike` representation, including the current `KBytesPage 512`
kernel tree, reads big-endian fields identically to its canonical byte snapshot. -/
theorem ofPageLike_readBE?_snapshotBytes (P : Type) (n : Nat) [Silmaril.PageLike P n]
    (p : P) (offset width : Nat) :
    bytesModel.readBE? ((ofPageLike P n).snapshotBytes p) offset width =
      (ofPageLike P n).readBE? p offset width :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.ObservableBytesProofs.ofPageLike_readBE?_snapshotBytes P n p offset width

/-- The concrete 512-byte kernel page tree transports pointer reads through the
canonical byte snapshot.  This is observational; it does not assert literal tree
representation uniqueness. -/
theorem kernelNat512_readPagePointer?_snapshotBytes (p : Silmaril.KBytesPage 512)
    (offset : Nat) :
    bytesModel.readPagePointer? (kernelNat512Model.snapshotBytes p) offset =
      kernelNat512Model.readPagePointer? p offset :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.ObservableBytesProofs.kernelNat512_readPagePointer?_snapshotBytes p offset

namespace FixedBytes

/-- The extensional function model is terminal in the fixed-width category. -/
theorem toFnHom_unique {n : Nat} {A : FixedBytes n} (f : A ⟶ fn n) : f = toFnHom A :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.ObservableBytesProofs.FixedBytesProofs.toFnHom_unique f

theorem fn_isTerminal {n : Nat} (A : FixedBytes n) : ∃! _f : A ⟶ fn n, True :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.ObservableBytesProofs.FixedBytesProofs.fn_isTerminal A

/-- Any explicitly canonical fixed backend is terminal.  This is the theorem to
instantiate for future canonicalized or quotient-backed kernel trees. -/
theorem toCanonicalHom_unique {n : Nat} {A F : FixedBytes n} (c : Canonical F)
    (f : A ⟶ F) : f = toCanonicalHom A F c :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.ObservableBytesProofs.FixedBytesProofs.toCanonicalHom_unique c f

theorem canonical_isTerminal {n : Nat} {F : FixedBytes n} (c : Canonical F)
    (A : FixedBytes n) : ∃! _f : A ⟶ F, True :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.ObservableBytesProofs.FixedBytesProofs.canonical_isTerminal c A

/-- Exact hypothesis for claiming terminality of the current kernel `Nat`/512 tree:
provide a canonical representative for each 512-byte function and prove byte
extensionality of representation equality. -/
theorem kernelNat512_isTerminal_of_canonical (c : Canonical kernelNat512)
    (A : FixedBytes 512) : ∃! _f : A ⟶ kernelNat512, True :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.ObservableBytesProofs.FixedBytesProofs.kernelNat512_isTerminal_of_canonical c A

end FixedBytes

end ObservableBytes

end Silmaril.Formats.Sqlite.File.Observation
