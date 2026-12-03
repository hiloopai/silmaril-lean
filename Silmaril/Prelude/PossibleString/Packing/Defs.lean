module

public import Silmaril.Prelude.PossibleString.Window
public import Silmaril.Prelude.PackedNat.Bytes.Thms

/-! # Set-valued fixed-width packing

The canonical numeric representation is `PackedNat`, whose byte zero is the low
numeric lane.  Little-endian codecs use the supplied order directly.  Big-endian
codecs reverse the byte order at the boundary.  Checked constructors reject a
list longer than the declared width and pad shorter lists with high zero bytes.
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

end Silmaril.PossibleString
