module

public import Silmaril.Formats.Sqlite.File.Observation.Defs
public import Silmaril.Formats.Sqlite.PageTree.Thms

/-!
# Fixed-width terminal normal forms for page-tree stores

These results are separated from the backend view adapters.  They do not define a `File.View.Ops`
instance or a slice adapter.  The carrier is a checked canonical normal-form subtype of the real
`PageTree.Store`: fixed length and equality to `Store.ofList store.toList`.
-/

@[expose] public section

namespace Silmaril.Formats.Sqlite.PageTree

open Silmaril.Formats.Sqlite.File.Observation

namespace Store

/-- Canonical fixed-length page-tree stores: actual `PageTree.Store` values that are already the
backend's `Store.ofList` normal form and whose logical length is fixed. -/
abbrev CanonicalFixed (n : Nat) : Type :=
  { store : Store // store.logicalLen = n ∧ store = Store.ofList store.toList }

namespace CanonicalFixed

/-- Build the canonical store for a fixed byte function, packed by the page-tree backend into
512-byte chunks. -/
def ofFn {n : Nat} (f : Fin n → UInt8) : CanonicalFixed n :=
  let bytes := List.ofFn f
  ⟨Store.ofList bytes, by simp [bytes], by simp [bytes]⟩

/-- Total byte observation at fixed geometry, obtained from the real store lookup. -/
def byte {n : Nat} (store : CanonicalFixed n) (i : Fin n) : UInt8 :=
  (store.1.byte? i.val).getD 0

end CanonicalFixed

/-- The fixed-geometry category object for canonical page-tree stores of length `n`. -/
def canonicalFixedBytes (n : Nat) : ObservableBytes.FixedBytes n where
  Carrier := CanonicalFixed n
  byte := CanonicalFixed.byte

end Store

end Silmaril.Formats.Sqlite.PageTree
