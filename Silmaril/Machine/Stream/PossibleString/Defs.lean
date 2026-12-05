module

public import Silmaril.Prelude.Cellwise.Basic
public import Silmaril.Prelude.Bytes.Thms
public import Silmaril.Prelude.Span.KBytes.Thms
public import Silmaril.Prelude.Stream.Finite.Bytes.Thms
public import Silmaril.Prelude.Stream.Fixed.Thms
public import Silmaril.Machine.Stream.Page.Thms
public import Silmaril.Machine.HDD.Thms

/-! # Partial byte observations of executable byte sources

A `ByteObservation` reads at most one byte at each natural offset. In general `none`
only means that the offset is absent: an arbitrary observation may have interior
holes, present bytes after a hole, or infinitely many present offsets. A stored zero
byte reads as `some 0`, never as `none`. This is only an observation interface: it
is not a memory model and owns no store, footprint or write semantics.

Each finite-source adapter below reads its own indexed byte directly, without first
flattening the source to a list. These adapters are dense: each has a logical end
`n`, every offset below `n` is present, and `none` holds exactly at and past `n`
(the `_eq_none_iff` laws). The logical end comes from the source:

* `ofList`: the length; `ofByteArray`: the size;
* `ofKBytes`: the cached `KBytes.len` (equal to the list length for `KBytes.wf` trees);
* `ofByteStream s n`: an explicit logical length `n` for a zero-tailed stream;
* `ofByteAligned` and `ofFixedBits`: the stream EOF, in whole bytes;
* `ofPage`: the `2 ^ h` bytes of the page;
* `ofFile`: `File.byteLength`, through a clipped one-byte `File.readRange`.

The zero-tailed stream readers (`ByteStream.get`, `File.readByte`) also return `0`
at EOF; these adapters keep that tail out. `toPoint` gives the deterministic
`Cellwise.BytePoint` whose support is the set of present offsets.
-/

@[expose] public section

namespace Silmaril.PossibleString

open Silmaril.Cellwise

/-- A deterministic partial byte reader. `none` is absence; it means logical EOF only for
the dense finite-source adapters below. -/
abbrev ByteObservation := Nat → Option UInt8

namespace ByteObservation

/-- The pointwise possible-value view: a present byte is a singleton, an absent offset is
empty. -/
def toPoint (m : ByteObservation) : BytePoint := fun i =>
  match m i with
  | some b => {b}
  | none => ∅

/-- Read a list at an index. -/
def ofList (bytes : List UInt8) : ByteObservation := fun i => bytes[i]?

/-- Read a `ByteArray` at an index. -/
def ofByteArray (bytes : ByteArray) : ByteObservation := fun i => bytes[i]?

/-- Read a `KBytes` tree at an index, descending the tree (`KBytes.get?`). -/
def ofKBytes (bytes : KBytes) : ByteObservation := bytes.get?

/-- Read a zero-tailed stream up to an explicit logical length. -/
def ofByteStream (bytes : Streams.ByteStream) (logicalLength : Nat) : ByteObservation :=
  fun i => if i < logicalLength then some (bytes.get i) else none

/-- Read a byte-aligned finite stream up to its EOF. -/
def ofByteAligned (bytes : Streams.ByteAligned) : ByteObservation :=
  ofByteStream bytes.val.bits.toBytes bytes.byteLength

/-- Read a whole number of fixed bytes up to their EOF. -/
def ofFixedBits {width : Nat} (bytes : Streams.FixedBits (8 * width)) : ByteObservation :=
  ofByteAligned bytes.toByteAligned

/-- Read the `2 ^ h` in-bounds bytes of a page. -/
def ofPage {h : Nat} (page : Streams.PageContent h) : ByteObservation := fun i =>
  if hi : i < 2 ^ h then some (page.read ⟨i, hi⟩) else none

/-- Read a disk file through its clipped range reader; the range is empty at EOF. -/
def ofFile {pageLog : Nat} (file : Machine.HDD.File pageLog) : ByteObservation := fun i =>
  (file.readRange i 1).get? 0

end ByteObservation

/-- `candidate` is the slice of `source` selected by a span that fits inside it. -/
def spanCandidate (source : KBytes) (span : Span.Absolute) (candidate : List UInt8) : Prop :=
  span.Fits source.len ∧ candidate = (source.toList.drop span.start).take span.length

end Silmaril.PossibleString
