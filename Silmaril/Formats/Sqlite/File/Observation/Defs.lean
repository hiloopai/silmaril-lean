module

public import Silmaril.Formats.Sqlite.File.Defs
public import Silmaril.Prelude.Pages.Defs
public import Mathlib.CategoryTheory.Category.Basic

/-!
# Observable finite byte implementations for SQLite page validation

This module is a small standalone seam for observation/transport facts around the
production `File.View.Ops` / `Page.Ops` / `Image.Ops` APIs.

An object is an implementation with only two observations: finite logical length and an
optional byte lookup.  The laws say lookups are total exactly inside the logical length and
`none` outside it.  Morphisms are concrete translations that preserve logical length and
every byte observation; they do not identify arbitrary representation fields.

The canonical finite-byte target is `bytesModel`, backed by `Silmaril.Formats.Bytes`
(a `ByteArray` wrapper with a proven list normal form).  Terminality theorems live
in `Thms`: uniqueness is literal equality only for that canonical representation;
other backends use observational equality or explicit canonicality hypotheses.
-/

@[expose] public section

namespace Silmaril.Formats.Sqlite.File.Observation

open CategoryTheory
open Silmaril.Formats
open Silmaril.Formats.Sqlite.File

universe u v

/-- A morphism between production `File.View.Ops` views: exactly preservation of extent and every
byte observation.  This is observation theory over the #10338 API, not a replacement view API. -/
@[ext] structure ViewHom (V : Type u) (W : Type v) [opsV : View.Ops V] [opsW : View.Ops W] where
  map : V → W
  extent_eq : ∀ view, opsW.extent (map view) = opsV.extent view
  byte_eq : ∀ view i, opsW.byte? (map view) i = opsV.byte? view i

/-- A finite byte-observable implementation.

`byte? x i` must return a byte for every `i < logicalLen x`, and `none` for every
`logicalLen x ≤ i`.  The carrier may contain arbitrary representation-specific
metadata; the category below observes only these two operations. -/
structure ObservableBytes where
  Carrier : Type u
  logicalLen : Carrier → Nat
  byte? : Carrier → Nat → Option UInt8
  byte?_in : ∀ x i, i < logicalLen x → ∃ b, byte? x i = some b
  byte?_out : ∀ x i, logicalLen x ≤ i → byte? x i = none

namespace ObservableBytes

/-- Bundle any lawful `File.View.Ops` implementation as an observable-byte object. -/
def ofViewOps (V : Type u) [View.Ops V] [View.LawfulOps V] : ObservableBytes where
  Carrier := V
  logicalLen := View.Ops.extent
  byte? := View.Ops.byte?
  byte?_in := View.LawfulOps.byte?_inBounds
  byte?_out := View.LawfulOps.byte?_outOfBounds

/-- Morphisms preserve exactly the finite byte observation. -/
@[ext] structure Hom (A B : ObservableBytes.{u}) where
  map : A.Carrier → B.Carrier
  logicalLen_eq : ∀ x, B.logicalLen (map x) = A.logicalLen x
  byte_eq : ∀ x i, B.byte? (map x) i = A.byte? x i

instance : Category ObservableBytes where
  Hom A B := Hom A B
  id A := ⟨id, fun _ => rfl, fun _ _ => rfl⟩
  comp f g :=
    ⟨fun x => g.map (f.map x),
      fun x => (g.logicalLen_eq (f.map x)).trans (f.logicalLen_eq x),
      fun x i => (g.byte_eq (f.map x) i).trans (f.byte_eq x i)⟩
  id_comp f := by apply Hom.ext; rfl
  comp_id f := by apply Hom.ext; rfl
  assoc f g h := by apply Hom.ext; rfl

/-- Observational equality inside one implementation.  This is intentionally
separate from literal equality of backend representations. -/
def ObsEq (A : ObservableBytes) (x y : A.Carrier) : Prop :=
  A.logicalLen x = A.logicalLen y ∧ ∀ i, A.byte? x i = A.byte? y i

/-- The canonical list of observed bytes of an implementation value. -/
def snapshotList (A : ObservableBytes) (x : A.Carrier) : List UInt8 :=
  (List.range (A.logicalLen x)).map fun i => (A.byte? x i).getD 0

/-- The canonical byte string of an implementation value. -/
def snapshotBytes (A : ObservableBytes) (x : A.Carrier) : Bytes :=
  Bytes.ofList (A.snapshotList x)

/-- Concrete finite bytes, backed by `ByteArray`, as an observable implementation. -/
def bytesModel : ObservableBytes where
  Carrier := Bytes
  logicalLen := Bytes.length
  byte? bytes i := bytes.toList[i]?
  byte?_in bytes i h := by
    refine ⟨bytes.toList[i]'(by rw [Bytes.length_toList]; exact h), ?_⟩
    exact List.getElem?_eq_getElem (by rw [Bytes.length_toList]; exact h)
  byte?_out bytes i h := by
    exact List.getElem?_eq_none (by rw [Bytes.length_toList]; exact h)

/-- A fixed-width `PageLike` page as a finite byte-observable implementation. -/
def ofPageLike (P : Type u) (n : Nat) [Silmaril.PageLike P n] : ObservableBytes where
  Carrier := P
  logicalLen _ := n
  byte? p i := if h : i < n then some (Silmaril.PageLike.get p ⟨i, h⟩) else none
  byte?_in p i h := ⟨Silmaril.PageLike.get p ⟨i, h⟩, by simp [h]⟩
  byte?_out p i h := by simp [Nat.not_lt_of_ge h]

/-- The current kernel `Nat`-packed 512-byte page-tree backend, viewed only
through bytes.  This is not asserted terminal by representation equality here;
`Thms` records the canonicality hypotheses needed for such a claim. -/
abbrev kernelNat512Model : ObservableBytes := ofPageLike (Silmaril.KBytesPage 512) 512

/-- Map any lawful implementation to canonical finite bytes. -/
def toBytesHom (A : ObservableBytes) : Hom A bytesModel where
  map := A.snapshotBytes
  logicalLen_eq := by
    intro x
    simp [snapshotBytes, snapshotList, bytesModel, Bytes.length_ofList]
  byte_eq := by
    intro x i
    by_cases h : i < A.logicalLen x
    · obtain ⟨b, hb⟩ := A.byte?_in x i h
      simp [snapshotBytes, snapshotList, bytesModel, Bytes.toList_ofList, h, hb]
    · have hout : A.logicalLen x ≤ i := Nat.le_of_not_gt h
      have hlen : (A.snapshotList x).length ≤ i := by
        simp [snapshotList, hout]
      change (A.snapshotBytes x).toList[i]? = A.byte? x i
      rw [snapshotBytes, Bytes.toList_ofList, List.getElem?_eq_none hlen,
        A.byte?_out x i hout]

/-- Read a bounded slice.  Unlike clamping APIs, an out-of-bounds slice is `none`. -/
def readSlice? (A : ObservableBytes) (x : A.Carrier) (offset count : Nat) : Option (List UInt8) :=
  if offset + count ≤ A.logicalLen x then
    some ((List.range count).map fun i => (A.byte? x (offset + i)).getD 0)
  else
    none

/-- Big-endian bounded natural read, matching SQLite's page-header convention. -/
def readBE? (A : ObservableBytes) (x : A.Carrier) (offset width : Nat) : Option Nat :=
  (List.range width).foldlM (fun acc i => do
    pure (acc * 256 + (← A.byte? x (offset + i)).toNat)) 0

/-- Little-endian bounded natural byte for callers whose formats need it. -/
def readLE? (A : ObservableBytes) (x : A.Carrier) (offset width : Nat) : Option Nat :=
  (List.range width).foldlM (fun acc i => do
    pure (acc + (← A.byte? x (offset + i)).toNat * 256^i)) 0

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
def readBtreePageKind? (A : ObservableBytes) (x : A.Carrier) (pageOne : Bool) :
    Option BtreePageKind := do
  BtreePageKind.ofByte? (← A.byte? x (btreeHeaderOffset pageOne))

/-- A second generic decoder used by b-tree and freelist-style callers: byte a
4-byte big-endian page pointer from a bounded byte implementation. -/
def readPagePointer? (A : ObservableBytes) (x : A.Carrier) (offset : Nat) : Option Nat :=
  A.readBE? x offset 4

/-- A fixed-width category: useful for exact page geometries such as 512-byte
kernel-tree pages.  Objects expose bytes at all `Fin n` positions. -/
structure FixedBytes (n : Nat) where
  Carrier : Type u
  byte : Carrier → Fin n → UInt8

namespace FixedBytes

/-- Morphisms in fixed geometry preserve every byte position. -/
@[ext] structure Hom {n : Nat} (A B : FixedBytes.{u} n) where
  map : A.Carrier → B.Carrier
  byte_eq : ∀ x i, B.byte (map x) i = A.byte x i

instance (n : Nat) : Category (FixedBytes n) where
  Hom A B := Hom A B
  id A := ⟨id, fun _ _ => rfl⟩
  comp f g := ⟨fun x => g.map (f.map x), fun x i => (g.byte_eq (f.map x) i).trans (f.byte_eq x i)⟩
  id_comp f := by apply Hom.ext; rfl
  comp_id f := by apply Hom.ext; rfl
  assoc f g h := by apply Hom.ext; rfl

/-- The extensional fixed-width bytes object. -/
def fn (n : Nat) : FixedBytes n where
  Carrier := Fin n → UInt8
  byte f i := f i

/-- Any `PageLike` page as a fixed-geometry object. -/
def ofPageLike (P : Type u) (n : Nat) [Silmaril.PageLike P n] : FixedBytes n where
  Carrier := P
  byte p i := Silmaril.PageLike.get p i

/-- Current kernel `Nat`-packed 512-byte page tree at fixed geometry. -/
abbrev kernelNat512 : FixedBytes 512 := ofPageLike (Silmaril.KBytesPage 512) 512

/-- Explicit hypotheses under which a fixed backend is canonical, hence
terminal in the fixed-width observational category.  `repr` chooses the backend
representative for each byte function, `byte_repr` says it observes those bytes,
and `ext` says no representation-sensitive metadata remains in equality. -/
structure Canonical {n : Nat} (F : FixedBytes n) where
  repr : (Fin n → UInt8) → F.Carrier
  byte_repr : ∀ f i, F.byte (repr f) i = f i
  ext : ∀ x y, (∀ i, F.byte x i = F.byte y i) → x = y

/-- Map a fixed-geometry implementation to the extensional function model. -/
def toFnHom {n : Nat} (A : FixedBytes n) : Hom A (fn n) where
  map x i := A.byte x i
  byte_eq := by intro x i; rfl

/-- Map a fixed-geometry implementation to any explicitly canonical backend. -/
def toCanonicalHom {n : Nat} (A F : FixedBytes n) (c : Canonical F) : Hom A F where
  map x := c.repr (fun i => A.byte x i)
  byte_eq := by intro x i; exact c.byte_repr (fun i => A.byte x i) i

end FixedBytes

end ObservableBytes

end Silmaril.Formats.Sqlite.File.Observation
