module

public import Silmaril.Formats.Linux.Pagemap.IndexDefs
public import Silmaril.Prelude.Bytes.Defs
public import Silmaril.Prelude.Span.Defs
public import Init.Data.List.OfFn

/-! Fixed-width reads for Linux proc files laid out as consecutive eight-byte records.
The caller supplies the source machine's byte order and a mapping from a decoded word to
its record. The decoder assumes correct `KBytes` length caches, as does `KBytes.read`.
Use `WordWindow.whole` to require the entire supplied buffer to consist of complete words.

Linux interface reference: <https://docs.kernel.org/admin-guide/mm/pagemap.html>. -/

@[expose] public section

namespace Silmaril.Formats.Linux.Pagemap

universe u
variable {α : Type u}

/-- Byte order of the machine that produced the bytes. -/
inductive ByteOrder where
  | little
  | big
  deriving DecidableEq, Repr

/-- A byte buffer covers `[sourceBase, sourceBase + source.len)` in file coordinates.
The requested half-open range is also in file coordinates. Only the requested offset and
length need eight-byte alignment. An empty range can sit at either boundary if aligned. -/
structure WordWindow where
  sourceBase : Nat
  span : Span
  deriving DecidableEq, Repr

namespace WordWindow

def first (window : WordWindow) : Nat := window.span.start / 8

def count (window : WordWindow) : Nat := window.span.length / 8

/-- Buffer-relative byte offset of a window-relative word ordinal. -/
def byteOffset (window : WordWindow) (ordinal : Nat) : Nat :=
  window.span.start - window.sourceBase + 8 * ordinal

/-- All bytes of a buffer read at the given file offset. -/
def whole (source : KBytes) (sourceBase : Nat) : WordWindow :=
  ⟨sourceBase, ⟨sourceBase, source.len⟩⟩

/-- Exact alignment and containment conditions for a successful request. -/
def Valid (window : WordWindow) (source : KBytes) : Prop :=
  window.span.start % 8 = 0 ∧ window.span.length % 8 = 0 ∧
    window.span.Within ⟨window.sourceBase, source.len⟩

end WordWindow

inductive WordError where
  | unalignedOffset (offset : Nat)
  | unalignedLength (length : Nat)
  | outOfBounds
  deriving DecidableEq, Repr

/-- Validate alignment, then both boundaries against the logical byte extent. -/
def WordWindow.checkExtent (window : WordWindow) (length : Nat) : Except WordError Unit :=
  if window.span.start % 8 ≠ 0 then .error (.unalignedOffset window.span.start)
  else if window.span.length % 8 ≠ 0 then .error (.unalignedLength window.span.length)
  else if window.span.Within ⟨window.sourceBase, length⟩ then .ok ()
  else .error .outOfBounds

/-- Validate against the cached extent of a `KBytes` buffer. -/
def WordWindow.check (window : WordWindow) (source : KBytes) : Except WordError Unit :=
  window.checkExtent source.len

namespace WordBytes

/-- Reverse the low `width` base-256 digits of a packed value. -/
def reversePacked : Nat → Nat → Nat
  | 0, _ => 0
  | width + 1, value =>
    reversePacked width (value / 256) + 256 ^ width * (value % 256)

/-- Word-decoder boundary. Given a buffer-relative offset with eight available bytes, read
one packed span and interpret its byte order. `wordSpec` states the byte semantics that a
future verified fixed-width adapter can use. -/
def readWord (order : ByteOrder) (source : KBytes) (offset : Nat) : UInt64 :=
  let packed := source.read offset 8
  UInt64.ofNat (match order with
    | .little => packed
    | .big => reversePacked 8 packed)

/-- Transparent interpretation of the eight bytes of one word, in wire order. -/
def wordSpec (order : ByteOrder) (bytes : List UInt8) : UInt64 :=
  UInt64.ofNat (KBytes.leVal (match order with
    | .little => bytes
    | .big => bytes.reverse))

/-- Specification for a window, using the logical byte list and window-relative ordinals. -/
def listSpec (order : ByteOrder) (decode : UInt64 → α) (bytes : List UInt8)
    (window : WordWindow) : ListTable α :=
  ⟨window.first, List.ofFn fun ordinal : Fin window.count =>
    decode (wordSpec order ((bytes.drop (window.byteOffset ordinal.val)).take 8))⟩

/-- Validate the window even when the key is outside it. An in-window key reads one
eight-byte span. A key outside the half-open record interval returns `ok none`. -/
def lookup (order : ByteOrder) (decode : UInt64 → α) (source : KBytes)
    (window : WordWindow) (key : Nat) : Except WordError (Option α) :=
  (window.check source).map fun _ =>
    let ordinal := key - window.first
    if window.first ≤ key ∧ ordinal < window.count then
      some (decode (readWord order source (window.byteOffset ordinal)))
    else none

/-- Loop over the exact record count with one packed eight-byte read per iteration.
Each read descends only to the selected span and may cross leaf boundaries. For a tree
of height `h`, this visits O(h) nodes per record and allocates the output array directly.
Leaf arithmetic also depends on the size of the packed leaf. -/
def parseArray (order : ByteOrder) (decode : UInt64 → α) (source : KBytes)
    (window : WordWindow) : Except WordError (ArrayTable α) :=
  (window.check source).map fun _ =>
    ⟨window.first, Array.ofFn fun ordinal : Fin window.count =>
      decode (readWord order source (window.byteOffset ordinal.val))⟩

def parseList (order : ByteOrder) (decode : UInt64 → α) (source : KBytes)
    (window : WordWindow) : Except WordError (ListTable α) :=
  (parseArray order decode source window).map ArrayTable.toList

def parseTree (order : ByteOrder) (decode : UInt64 → α) (source : KBytes)
    (window : WordWindow) : Except WordError (TreeTable α) :=
  (parseArray order decode source window).map TreeTable.ofArray

end WordBytes

end Silmaril.Formats.Linux.Pagemap
