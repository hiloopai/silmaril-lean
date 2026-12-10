module

public import Silmaril.Formats.Sqlite.File.Observation.Defs
import Silmaril.Proofs.Formats.Sqlite.File.Observation

/-!
# Theorems for observable SQLite page implementations

The statements here keep representation equality separate from byte observation.
`bytesImpl` is terminal because `Bytes` has a canonical list/`ByteArray` normal
form.  Other page/tree backends get transport theorems immediately, and get
terminality only from explicit `FixedImpl.Canonical` hypotheses (or a future
observational quotient).
-/

public section

namespace Silmaril.Formats.Sqlite.File.Observation

open CategoryTheory
open Silmaril.Formats

namespace PageImpl

theorem snapshotList_length (A : PageImpl) (x : A.Carrier) :
    (A.snapshotList x).length = A.extent x :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.PageImplProofs.snapshotList_length A x

theorem snapshotList_get? (A : PageImpl) (x : A.Carrier) (i : Nat) :
    (A.snapshotList x)[i]? = A.read? x i :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.PageImplProofs.snapshotList_get? A x i

theorem snapshotBytes_length (A : PageImpl) (x : A.Carrier) :
    (A.snapshotBytes x).length = A.extent x :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.PageImplProofs.snapshotBytes_length A x

theorem snapshotBytes_get? (A : PageImpl) (x : A.Carrier) (i : Nat) :
    (A.snapshotBytes x).toList[i]? = A.read? x i :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.PageImplProofs.snapshotBytes_get? A x i

theorem ObsEq.refl (A : PageImpl) (x : A.Carrier) : A.ObsEq x x :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.PageImplProofs.ObsEq_refl A x

theorem ObsEq.symm {A : PageImpl} {x y : A.Carrier} (h : A.ObsEq x y) : A.ObsEq y x :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.PageImplProofs.ObsEq_symm h

theorem ObsEq.trans {A : PageImpl} {x y z : A.Carrier}
    (hxy : A.ObsEq x y) (hyz : A.ObsEq y z) : A.ObsEq x z :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.PageImplProofs.ObsEq_trans hxy hyz

theorem Hom.preserves_obsEq {A B : PageImpl} (f : A ⟶ B) {x y : A.Carrier}
    (h : A.ObsEq x y) : B.ObsEq (f.map x) (f.map y) :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.PageImplProofs.Hom_preserves_obsEq f h

/-- `bytesImpl` is terminal: every lawful implementation has the unique
observation-preserving map to the canonical `ByteArray`-backed byte string. -/
theorem toBytesHom_unique {A : PageImpl} (f : A ⟶ bytesImpl) : f = toBytesHom A :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.PageImplProofs.toBytesHom_unique f

theorem bytesImpl_isTerminal (A : PageImpl) : ∃! _f : A ⟶ bytesImpl, True :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.PageImplProofs.bytesImpl_isTerminal A

theorem readSlice?_eq_some_of_le {A : PageImpl} (x : A.Carrier) {offset count : Nat}
    (h : offset + count ≤ A.extent x) :
    A.readSlice? x offset count =
      some ((List.range count).map fun i => (A.read? x (offset + i)).getD 0) :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.PageImplProofs.readSlice?_eq_some_of_le x h

theorem readSlice?_eq_none_of_not_le {A : PageImpl} (x : A.Carrier) {offset count : Nat}
    (h : ¬ offset + count ≤ A.extent x) : A.readSlice? x offset count = none :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.PageImplProofs.readSlice?_eq_none_of_not_le x h

theorem readSlice?_hom {A B : PageImpl} (f : A ⟶ B) (x : A.Carrier)
    (offset count : Nat) :
    B.readSlice? (f.map x) offset count = A.readSlice? x offset count :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.PageImplProofs.readSlice?_hom f x offset count

theorem readBE?_hom {A B : PageImpl} (f : A ⟶ B) (x : A.Carrier)
    (offset width : Nat) : B.readBE? (f.map x) offset width = A.readBE? x offset width :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.PageImplProofs.readBE?_hom f x offset width

theorem readLE?_hom {A B : PageImpl} (f : A ⟶ B) (x : A.Carrier)
    (offset width : Nat) : B.readLE? (f.map x) offset width = A.readLE? x offset width :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.PageImplProofs.readLE?_hom f x offset width

theorem readSlice?_congr {A : PageImpl} {x y : A.Carrier} (h : A.ObsEq x y)
    (offset count : Nat) : A.readSlice? x offset count = A.readSlice? y offset count :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.PageImplProofs.readSlice?_congr h offset count

theorem readBE?_congr {A : PageImpl} {x y : A.Carrier} (h : A.ObsEq x y)
    (offset width : Nat) : A.readBE? x offset width = A.readBE? y offset width :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.PageImplProofs.readBE?_congr h offset width

theorem readLE?_congr {A : PageImpl} {x y : A.Carrier} (h : A.ObsEq x y)
    (offset width : Nat) : A.readLE? x offset width = A.readLE? y offset width :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.PageImplProofs.readLE?_congr h offset width

theorem readBtreePageKind?_hom {A B : PageImpl} (f : A ⟶ B) (x : A.Carrier)
    (pageOne : Bool) :
    B.readBtreePageKind? (f.map x) pageOne = A.readBtreePageKind? x pageOne :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.PageImplProofs.readBtreePageKind?_hom f x pageOne

theorem readBtreePageKind?_congr {A : PageImpl} {x y : A.Carrier} (h : A.ObsEq x y)
    (pageOne : Bool) : A.readBtreePageKind? x pageOne = A.readBtreePageKind? y pageOne :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.PageImplProofs.readBtreePageKind?_congr h pageOne

theorem readBtreePageKind?_some_bounds {A : PageImpl} {x : A.Carrier} {pageOne : Bool}
    {kind : BtreePageKind} (h : A.readBtreePageKind? x pageOne = some kind) :
    btreeHeaderOffset pageOne < A.extent x :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.PageImplProofs.readBtreePageKind?_some_bounds h

theorem readPagePointer?_hom {A B : PageImpl} (f : A ⟶ B) (x : A.Carrier)
    (offset : Nat) : B.readPagePointer? (f.map x) offset = A.readPagePointer? x offset :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.PageImplProofs.readPagePointer?_hom f x offset

theorem readPagePointer?_congr {A : PageImpl} {x y : A.Carrier} (h : A.ObsEq x y)
    (offset : Nat) : A.readPagePointer? x offset = A.readPagePointer? y offset :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.PageImplProofs.readPagePointer?_congr h offset

/-- Any `PageLike` representation, including the current `KBytesPage 512`
kernel tree, reads big-endian fields identically to its canonical byte snapshot. -/
theorem ofPageLike_readBE?_snapshotBytes (P : Type) (n : Nat) [Silmaril.PageLike P n]
    (p : P) (offset width : Nat) :
    bytesImpl.readBE? ((ofPageLike P n).snapshotBytes p) offset width =
      (ofPageLike P n).readBE? p offset width :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.PageImplProofs.ofPageLike_readBE?_snapshotBytes P n p offset width

/-- The concrete 512-byte kernel page tree transports pointer reads through the
canonical byte snapshot.  This is observational; it does not assert literal tree
representation uniqueness. -/
theorem kernelNat512_readPagePointer?_snapshotBytes (p : Silmaril.KBytesPage 512)
    (offset : Nat) :
    bytesImpl.readPagePointer? (kernelNat512Impl.snapshotBytes p) offset =
      kernelNat512Impl.readPagePointer? p offset :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.PageImplProofs.kernelNat512_readPagePointer?_snapshotBytes p offset

namespace FixedImpl

/-- The extensional function model is terminal in the fixed-width category. -/
theorem toFnHom_unique {n : Nat} {A : FixedImpl n} (f : A ⟶ fn n) : f = toFnHom A :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.PageImplProofs.FixedImplProofs.toFnHom_unique f

theorem fn_isTerminal {n : Nat} (A : FixedImpl n) : ∃! _f : A ⟶ fn n, True :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.PageImplProofs.FixedImplProofs.fn_isTerminal A

/-- Any explicitly canonical fixed backend is terminal.  This is the theorem to
instantiate for future canonicalized or quotient-backed kernel trees. -/
theorem toCanonicalHom_unique {n : Nat} {A F : FixedImpl n} (c : Canonical F)
    (f : A ⟶ F) : f = toCanonicalHom A F c :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.PageImplProofs.FixedImplProofs.toCanonicalHom_unique c f

theorem canonical_isTerminal {n : Nat} {F : FixedImpl n} (c : Canonical F)
    (A : FixedImpl n) : ∃! _f : A ⟶ F, True :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.PageImplProofs.FixedImplProofs.canonical_isTerminal c A

/-- Exact hypothesis for claiming terminality of the current kernel `Nat`/512 tree:
provide a canonical representative for each 512-byte function and prove byte
extensionality of representation equality. -/
theorem kernelNat512_isTerminal_of_canonical (c : Canonical kernelNat512)
    (A : FixedImpl 512) : ∃! _f : A ⟶ kernelNat512, True :=
  Silmaril.Proofs.Formats.Sqlite.File.Observation.PageImplProofs.FixedImplProofs.kernelNat512_isTerminal_of_canonical c A

end FixedImpl

end PageImpl

end Silmaril.Formats.Sqlite.File.Observation
