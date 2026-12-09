module

public import Silmaril.Parse.ByteParse.Defs

/-! Fixed-width binary integers over the `ByteParse` cursor. The width is in
octets and is supplied by the caller. Use `.parse` for a prefix in a byte window
and `ByteParse.runAll` for a whole input. A successful prefix returns the first
unconsumed position, so the suffix can be read by the next parser. Short fields
report `.eof` at the first unavailable byte. Whole-input parsing reports
`.trailing` at the first extra byte.

The unsigned carrier is a `BitVec` of the corresponding bit width. The signed
view uses `BitVec.toInt`: the high bit has weight `-2^(8 * width - 1)` for a
positive width. A zero-octet field consumes nothing and has value zero.
-/

@[expose] public section

namespace Silmaril.Parse.ByteParse.FixedInt

/-- The order of octets in an integer field. -/
inductive Endian where
  | little
  | big
  deriving DecidableEq, Repr

/-- Parse a word of exactly `width` octets within the input window. -/
@[inline] def unsigned (order : Endian) (width : Nat) : Grammar (BitVec (8 * width)) :=
  (match order with
    | .little => Grammar.le width
    | .big => Grammar.be width).map (BitVec.ofNat (8 * width))

/-- Parse the same word as a signed two's-complement integer. -/
@[inline] def signed (order : Endian) (width : Nat) : Grammar Int :=
  (unsigned order width).map BitVec.toInt

/-- Serialize a fixed-width word in wire order. -/
def encode (order : Endian) {width : Nat} (word : BitVec (8 * width)) : Bytes :=
  match order with
  | .little => Enc.le width word.toNat
  | .big => (Enc.le width word.toNat).reverse

end Silmaril.Parse.ByteParse.FixedInt
