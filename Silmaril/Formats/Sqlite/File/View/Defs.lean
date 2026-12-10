module

public import Silmaril.Formats.Sqlite.Defs
public import Init.Data.ByteArray.Lemmas

/-! # SQLite byte views

`View` is the existing concrete bounded slice over `Bytes`/`ByteArray`.
The `View.Ops` class is the operational interface used by generic SQLite
readers: byte lookup, observable extent, and bounded subviews.  It intentionally
does not include materialization; copying bytes remains an explicit operation on
concrete views.
-/

@[expose] public section
namespace Silmaril.Formats.Sqlite.File

universe u

/-- A bounded slice of a byte string.  The slice aliases `source`; only
`materialize` copies. -/
structure View where
  source : Bytes
  start : Nat
  length : Nat
  bounded : start + length ≤ source.length

namespace View

/-- Full-file view over existing `Bytes`, with no copy. -/
def ofBytes (bytes : Bytes) : View := ⟨bytes, 0, bytes.length, by omega⟩

/-- Full-file view over an existing `ByteArray`, with no array-to-list copy. -/
def ofByteArray (bytes : ByteArray) : View := ofBytes ⟨bytes⟩

/-- Byte at a zero-based offset in the observable slice. -/
def get? (view : View) (offset : Nat) : Option UInt8 :=
  if offset < view.length then view.source.data[view.start + offset]? else none

/-- Bounded half-open subview.  Returns `none` instead of clamping. -/
def sub? (view : View) (offset count : Nat) : Option View :=
  if h : offset + count ≤ view.length then
    some ⟨view.source, view.start + offset, count, by have := view.bounded; omega⟩
  else none

/-- Explicit copy of the visible slice. -/
def materialize (view : View) : Bytes :=
  ⟨view.source.data.extract view.start (view.start + view.length)⟩

/-- Big-endian bounded integer read on the concrete compatibility view. -/
def be? (view : View) (offset width : Nat) : Option Nat :=
  (List.range width).foldlM (fun acc i => do
    pure (acc * 256 + (← view.get? (offset + i)).toNat)) 0

/-- Little-endian bounded integer read on the concrete compatibility view. -/
def le? (view : View) (offset width : Nat) : Option Nat :=
  (List.range width).foldlM (fun acc i => do
    pure (acc + (← view.get? (offset + i)).toNat * 256^i)) 0

/-- Operational interface for dense byte views.

`extent` is the observable byte count.  `byte?` uses zero-based offsets and
returns `none` outside that extent.  `sub? v off n` is a bounded view of
`[off, off+n)`, with the same byte observations. Sharing the backing storage is an
implementation choice, outside the scope of the laws below. -/
class Ops (V : Type u) where
  extent : V → Nat
  byte? : V → Nat → Option UInt8
  sub? : V → Nat → Nat → Option V

/-- Laws for dense view implementations.  Sparse/paged representations with
holes should use a different refinement instead of this class. -/
class LawfulOps (V : Type u) [Ops V] : Prop where
  byte?_outOfBounds (view : V) (offset : Nat) :
    Ops.extent view ≤ offset → Ops.byte? view offset = none
  byte?_inBounds (view : V) (offset : Nat) :
    offset < Ops.extent view → ∃ byte, Ops.byte? view offset = some byte
  sub?_some {view part : V} {offset count : Nat} :
    Ops.sub? view offset count = some part →
      Ops.extent part = count ∧ offset + count ≤ Ops.extent view ∧
        ∀ i, i < count → Ops.byte? part i = Ops.byte? view (offset + i)
  sub?_of_le (view : V) (offset count : Nat) :
    offset + count ≤ Ops.extent view → ∃ part, Ops.sub? view offset count = some part
  sub?_none (view : V) (offset count : Nat) :
    Ops.extent view < offset + count → Ops.sub? view offset count = none

/-- Optional explicit materialization interface.  Generic readers should depend
on `Ops`, not this class. -/
class Materialize (V : Type u) [Ops V] where
  materialize : V → Bytes

/-- Observable extent of a generic view. -/
def extent {V : Type u} [Ops V] (view : V) : Nat := Ops.extent view

/-- Byte lookup for a generic view. -/
def byte? {V : Type u} [Ops V] (view : V) (offset : Nat) : Option UInt8 :=
  Ops.byte? view offset

/-- Bounded generic subview. -/
def subview? {V : Type u} [Ops V] (view : V) (offset count : Nat) : Option V :=
  Ops.sub? view offset count

/-- Generic big-endian bounded integer read, derived only from `byte?`. -/
def readBE? {V : Type u} [Ops V] (view : V) (offset width : Nat) : Option Nat :=
  (List.range width).foldlM (fun acc i => do
    pure (acc * 256 + (← byte? view (offset + i)).toNat)) 0

/-- Generic little-endian bounded integer read, derived only from `byte?`. -/
def readLE? {V : Type u} [Ops V] (view : V) (offset width : Nat) : Option Nat :=
  (List.range width).foldlM (fun acc i => do
    pure (acc + (← byte? view (offset + i)).toNat * 256^i)) 0

instance instOpsView : Ops View where
  extent := View.length
  byte? := View.get?
  sub? := View.sub?

instance instMaterializeView : Materialize View where
  materialize := View.materialize

instance instLawfulOpsView : LawfulOps View where
  byte?_outOfBounds view offset h := by
    change view.length ≤ offset at h
    exact ite_eq_right (Nat.not_lt_of_ge h)
  byte?_inBounds view offset h := by
    have inside : view.start + offset < view.source.data.size :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left h _) view.bounded
    exact ⟨_, (ite_eq_left h).trans (getElem?_pos view.source.data _ inside)⟩
  sub?_some {view part offset count} h := by
    change view.sub? offset count = some part at h
    change part.length = count ∧ offset + count ≤ view.length ∧
      ∀ i, i < count → part.get? i = view.get? (offset + i)
    grind [View.sub?, View.get?]
  sub?_of_le view offset count h := ⟨_, dite_eq_left h⟩
  sub?_none view offset count h := dite_eq_right (Nat.not_le_of_gt h)

@[simp] theorem readBE?_view (view : View) (offset width : Nat) :
    readBE? view offset width = view.be? offset width := rfl

@[simp] theorem readLE?_view (view : View) (offset width : Nat) :
    readLE? view offset width = view.le? offset width := rfl

end View

end Silmaril.Formats.Sqlite.File
