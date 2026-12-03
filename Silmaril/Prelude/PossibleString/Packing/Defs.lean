module

public import Silmaril.Prelude.PossibleString.Window
public import Silmaril.Prelude.PackedNat.Bytes.Thms

/-! # Set-valued fixed-width packing

The canonical numeric representation is `PackedNat`, whose byte zero is the low
numeric lane.  Little-endian codecs use the supplied order directly.  Big-endian
codecs reverse the byte order at the boundary.  Checked constructors reject a
list longer than the declared width and pad shorter little-endian inputs with
high zero bytes.  Big-endian inputs are reversed at the boundary, so their
short-input padding appears at the front of the decoded big-endian list.
-/

@[expose] public section

namespace Silmaril.PossibleString

universe u

variable {α : Type u}

/-- A set-valued point of fixed-width packed words. -/
abbrev PackedPoint (width : Nat) := Point (PackedNat width)

/-- Byte width with an explicit endian convention. -/
inductive Endian where
  | little
  | big
  deriving DecidableEq, Repr

/-- Checked little-endian encoding of at most `bytes` bytes. -/
def encodeLE? (bytes : Nat) (xs : List UInt8) : Option (PackedNat (8 * bytes)) :=
  PackedNat.ofListLE? xs

/-- Checked big-endian encoding of at most `bytes` bytes. -/
def encodeBE? (bytes : Nat) (xs : List UInt8) : Option (PackedNat (8 * bytes)) :=
  PackedNat.ofListLE? xs.reverse

/-- Checked exact-width little-endian encoding. -/
def encodeExactLE? (bytes : Nat) (xs : List UInt8) : Option (PackedNat (8 * bytes)) :=
  if _h : xs.length = bytes then encodeLE? bytes xs else none

/-- Checked exact-width big-endian encoding. -/
def encodeExactBE? (bytes : Nat) (xs : List UInt8) : Option (PackedNat (8 * bytes)) :=
  if _h : xs.length = bytes then encodeBE? bytes xs else none

/-- Fixed-width little-endian decoding. -/
def decodeLE {bytes : Nat} (x : PackedNat (8 * bytes)) : List UInt8 := x.toListLE

/-- Fixed-width big-endian decoding. -/
def decodeBE {bytes : Nat} (x : PackedNat (8 * bytes)) : List UInt8 := x.toListLE.reverse

/-- Checked encoding selected by endian order. -/
def encode? (order : Endian) (bytes : Nat) (xs : List UInt8) :
    Option (PackedNat (8 * bytes)) :=
  match order with
  | .little => encodeLE? bytes xs
  | .big => encodeBE? bytes xs

/-- Fixed-width decoding selected by endian order. -/
def decode (order : Endian) {bytes : Nat} (x : PackedNat (8 * bytes)) : List UInt8 :=
  match order with
  | .little => decodeLE x
  | .big => decodeBE x

/-- Independent byte choices packed into one fixed-width word. -/
def packWindowLE (w : Window UInt8) : Set (PackedNat (8 * w.length)) := {x |
  ∃ values : Fin w.length → UInt8,
    (∀ i, values i ∈ w.values i) ∧
      encodeLE? w.length (List.ofFn values) = some x}

/-- Independent byte choices packed in reverse byte order. -/
def packWindowBE (w : Window UInt8) : Set (PackedNat (8 * w.length)) := {x |
  ∃ values : Fin w.length → UInt8,
    (∀ i, values i ∈ w.values i) ∧
      encodeBE? w.length (List.ofFn values) = some x}

/-- Pack the values of a point at one contiguous window. -/
def packPointWindowLE (p : BytePoint) (start length : Nat) :
    Set (PackedNat (8 * length)) := packWindowLE (pointWindow p start length)

/-- Pack the values of a strided observation, retaining its source-coordinate law. -/
def packStridedWindowLE (w : StridedWindow UInt8) :
    Set (PackedNat (8 * w.length)) := packWindowLE w.toWindow

/-- A semantic finite word with lanes indexed independently. -/
abbrev WordView (α : Type u) (width : Nat) := Fin width → Set α

/-- Consecutive words extracted from a point at `wordIndex * width + lane`. -/
def consecutiveBlock (p : Point α) (width wordIndex : Nat) : WordView α width :=
  fun lane => p (wordIndex * width + lane.1)

/-- The canonical contiguous window for one width-scaled word. -/
def consecutiveWordWindow (p : Point UInt8) (width wordIndex : Nat) : Window UInt8 :=
  ⟨wordIndex * width, width, consecutiveBlock p width wordIndex⟩

/-- Pack one consecutive word using its source-coordinate view. -/
def packConsecutiveBlockLE (p : Point UInt8) (width wordIndex : Nat) :
    Set (PackedNat (8 * width)) := packWindowLE (consecutiveWordWindow p width wordIndex)

/-- A finite consecutive block view, indexed by word and lane. -/
def consecutiveBlocks (p : Point α) (width length : Nat) :
    Fin length → WordView α width :=
  fun wordIndex => consecutiveBlock p width wordIndex.1

/-- The sampled source coordinate of a lane in a consecutive block view. -/
def consecutiveCoord (width length : Nat) (wordIndex : Fin length) (lane : Fin width) : Nat :=
  wordIndex.1 * width + lane.1

end Silmaril.PossibleString
