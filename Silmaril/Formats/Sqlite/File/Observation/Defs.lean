module

public import Silmaril.Formats.Bytes
public import Silmaril.Prelude.Pages.Defs
public import Mathlib.CategoryTheory.Category.Basic

/-!
# Observable finite byte implementations for SQLite page validation

This module is a small standalone seam for in-kernel SQLite validation while the
production `File.Page` / `View` / `Image` and tree-backend APIs are still moving.

An object is an implementation with only two observations: finite extent and an
optional byte read.  The laws say reads are total exactly inside the extent and
`none` outside it.  Morphisms are concrete translations that preserve extent and
every byte observation; they do not identify arbitrary representation fields.

The canonical finite-byte target is `bytesImpl`, backed by `Silmaril.Formats.Bytes`
(a `ByteArray` wrapper with a proven list normal form).  Terminality theorems live
in `Thms`: uniqueness is literal equality only for that canonical representation;
other backends use observational equality or explicit canonicality hypotheses.
-/

@[expose] public section

namespace Silmaril.Formats.Sqlite.File.Observation

open CategoryTheory
open Silmaril.Formats

universe u v

/-- A finite byte-observable implementation.

`read? x i` must return a byte for every `i < extent x`, and `none` for every
`extent x ≤ i`.  The carrier may contain arbitrary representation-specific
metadata; the category below observes only these two operations. -/
structure PageImpl where
  Carrier : Type u
  extent : Carrier → Nat
  read? : Carrier → Nat → Option UInt8
  read?_in : ∀ x i, i < extent x → ∃ b, read? x i = some b
  read?_out : ∀ x i, extent x ≤ i → read? x i = none

namespace PageImpl

/-- Morphisms preserve exactly the finite byte observation. -/
@[ext] structure Hom (A B : PageImpl.{u}) where
  map : A.Carrier → B.Carrier
  extent_eq : ∀ x, B.extent (map x) = A.extent x
  read_eq : ∀ x i, B.read? (map x) i = A.read? x i

instance : Category PageImpl where
  Hom A B := Hom A B
  id A := ⟨id, fun _ => rfl, fun _ _ => rfl⟩
  comp f g :=
    ⟨fun x => g.map (f.map x),
      fun x => (g.extent_eq (f.map x)).trans (f.extent_eq x),
      fun x i => (g.read_eq (f.map x) i).trans (f.read_eq x i)⟩
  id_comp f := by apply Hom.ext; rfl
  comp_id f := by apply Hom.ext; rfl
  assoc f g h := by apply Hom.ext; rfl

/-- Observational equality inside one implementation.  This is intentionally
separate from literal equality of backend representations. -/
def ObsEq (A : PageImpl) (x y : A.Carrier) : Prop :=
  A.extent x = A.extent y ∧ ∀ i, A.read? x i = A.read? y i

/-- The canonical list of observed bytes of an implementation value. -/
def snapshotList (A : PageImpl) (x : A.Carrier) : List UInt8 :=
  (List.range (A.extent x)).map fun i => (A.read? x i).getD 0

/-- The canonical byte string of an implementation value. -/
def snapshotBytes (A : PageImpl) (x : A.Carrier) : Bytes :=
  Bytes.ofList (A.snapshotList x)

/-- Concrete finite bytes, backed by `ByteArray`, as an observable implementation. -/
def bytesImpl : PageImpl where
  Carrier := Bytes
  extent := Bytes.length
  read? bytes i := bytes.toList[i]?
  read?_in bytes i h := by
    refine ⟨bytes.toList[i]'(by rw [Bytes.length_toList]; exact h), ?_⟩
    exact List.getElem?_eq_getElem (by rw [Bytes.length_toList]; exact h)
  read?_out bytes i h := by
    exact List.getElem?_eq_none (by rw [Bytes.length_toList]; exact h)

/-- A fixed-width `PageLike` page as a finite byte-observable implementation. -/
def ofPageLike (P : Type u) (n : Nat) [Silmaril.PageLike P n] : PageImpl where
  Carrier := P
  extent _ := n
  read? p i := if h : i < n then some (Silmaril.PageLike.get p ⟨i, h⟩) else none
  read?_in p i h := ⟨Silmaril.PageLike.get p ⟨i, h⟩, by simp [h]⟩
  read?_out p i h := by simp [Nat.not_lt_of_ge h]

/-- The current kernel `Nat`-packed 512-byte page-tree backend, viewed only
through bytes.  This is not asserted terminal by representation equality here;
`Thms` records the canonicality hypotheses needed for such a claim. -/
abbrev kernelNat512Impl : PageImpl := ofPageLike (Silmaril.KBytesPage 512) 512

/-- Map any lawful implementation to canonical finite bytes. -/
def toBytesHom (A : PageImpl) : Hom A bytesImpl where
  map := A.snapshotBytes
  extent_eq := by
    intro x
    simp [snapshotBytes, snapshotList, bytesImpl, Bytes.length_ofList]
  read_eq := by
    intro x i
    by_cases h : i < A.extent x
    · obtain ⟨b, hb⟩ := A.read?_in x i h
      simp [snapshotBytes, snapshotList, bytesImpl, Bytes.toList_ofList, h, hb]
    · have hout : A.extent x ≤ i := Nat.le_of_not_gt h
      have hlen : (A.snapshotList x).length ≤ i := by
        simp [snapshotList, hout]
      change (A.snapshotBytes x).toList[i]? = A.read? x i
      rw [snapshotBytes, Bytes.toList_ofList, List.getElem?_eq_none hlen,
        A.read?_out x i hout]

/-- Read a bounded slice.  Unlike clamping APIs, an out-of-bounds slice is `none`. -/
def readSlice? (A : PageImpl) (x : A.Carrier) (offset count : Nat) : Option (List UInt8) :=
  if offset + count ≤ A.extent x then
    some ((List.range count).map fun i => (A.read? x (offset + i)).getD 0)
  else
    none

/-- Big-endian bounded natural read, matching SQLite's page-header convention. -/
def readBE? (A : PageImpl) (x : A.Carrier) (offset width : Nat) : Option Nat :=
  (List.range width).foldlM (fun acc i => do
    pure (acc * 256 + (← A.read? x (offset + i)).toNat)) 0

/-- Little-endian bounded natural read for callers whose formats need it. -/
def readLE? (A : PageImpl) (x : A.Carrier) (offset width : Nat) : Option Nat :=
  (List.range width).foldlM (fun acc i => do
    pure (acc + (← A.read? x (offset + i)).toNat * 256^i)) 0

/-- SQLite b-tree page tags used by the on-page header. -/
inductive BtreePageKind where
  | indexInterior
  | tableInterior
  | indexLeaf
  | tableLeaf
  deriving DecidableEq, Repr

/-- Decode SQLite's b-tree page-type byte. -/
def BtreePageKind.ofByte? : UInt8 → Option BtreePageKind
  | 2 => some .indexInterior
  | 5 => some .tableInterior
  | 10 => some .indexLeaf
  | 13 => some .tableLeaf
  | _ => none

/-- Page-one b-tree headers start after the 100-byte database header; all other
page-local b-tree headers start at zero. -/
def btreeHeaderOffset (pageOne : Bool) : Nat := if pageOne then 100 else 0

/-- A small generic decoder: dispatch on the SQLite b-tree page kind byte. -/
def readBtreePageKind? (A : PageImpl) (x : A.Carrier) (pageOne : Bool) :
    Option BtreePageKind := do
  BtreePageKind.ofByte? (← A.read? x (btreeHeaderOffset pageOne))

/-- A second generic decoder used by b-tree and freelist-style callers: read a
4-byte big-endian page pointer from a bounded byte implementation. -/
def readPagePointer? (A : PageImpl) (x : A.Carrier) (offset : Nat) : Option Nat :=
  A.readBE? x offset 4

/-- A fixed-width category: useful for exact page geometries such as 512-byte
kernel-tree pages.  Objects expose bytes at all `Fin n` positions. -/
structure FixedImpl (n : Nat) where
  Carrier : Type u
  read : Carrier → Fin n → UInt8

namespace FixedImpl

/-- Morphisms in fixed geometry preserve every byte position. -/
@[ext] structure Hom {n : Nat} (A B : FixedImpl.{u} n) where
  map : A.Carrier → B.Carrier
  read_eq : ∀ x i, B.read (map x) i = A.read x i

instance (n : Nat) : Category (FixedImpl n) where
  Hom A B := Hom A B
  id A := ⟨id, fun _ _ => rfl⟩
  comp f g := ⟨fun x => g.map (f.map x), fun x i => (g.read_eq (f.map x) i).trans (f.read_eq x i)⟩
  id_comp f := by apply Hom.ext; rfl
  comp_id f := by apply Hom.ext; rfl
  assoc f g h := by apply Hom.ext; rfl

/-- The extensional fixed-width bytes object. -/
def fn (n : Nat) : FixedImpl n where
  Carrier := Fin n → UInt8
  read f i := f i

/-- Any `PageLike` page as a fixed-geometry object. -/
def ofPageLike (P : Type u) (n : Nat) [Silmaril.PageLike P n] : FixedImpl n where
  Carrier := P
  read p i := Silmaril.PageLike.get p i

/-- Current kernel `Nat`-packed 512-byte page tree at fixed geometry. -/
abbrev kernelNat512 : FixedImpl 512 := ofPageLike (Silmaril.KBytesPage 512) 512

/-- Explicit hypotheses under which a fixed backend is canonical, hence
terminal in the fixed-width observational category.  `repr` chooses the backend
representative for each byte function, `read_repr` says it observes those bytes,
and `ext` says no representation-sensitive metadata remains in equality. -/
structure Canonical {n : Nat} (F : FixedImpl n) where
  repr : (Fin n → UInt8) → F.Carrier
  read_repr : ∀ f i, F.read (repr f) i = f i
  ext : ∀ x y, (∀ i, F.read x i = F.read y i) → x = y

/-- Map a fixed-geometry implementation to the extensional function model. -/
def toFnHom {n : Nat} (A : FixedImpl n) : Hom A (fn n) where
  map x i := A.read x i
  read_eq := by intro x i; rfl

/-- Map a fixed-geometry implementation to any explicitly canonical backend. -/
def toCanonicalHom {n : Nat} (A F : FixedImpl n) (c : Canonical F) : Hom A F where
  map x := c.repr (fun i => A.read x i)
  read_eq := by intro x i; exact c.read_repr (fun i => A.read x i) i

end FixedImpl

end PageImpl

end Silmaril.Formats.Sqlite.File.Observation
