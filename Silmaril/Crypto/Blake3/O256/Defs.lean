module

public import Silmaril.Crypto.Blake3.Compression.Defs
public import Init.Data.BitVec.Basic

/-! # 256-bit BLAKE3 values

`O256` is the type of a 256-bit BLAKE3 value — a chaining value (CV) or the first 32 bytes of a
root output — as one bit vector. Word `i` of a `CV` occupies bits `[32 i, 32 i + 32)`, so the
little-endian byte order of `O256` is the byte order of `digestBytes`.

`O256` does not say whether a value is an internal CV or a root output: those are produced by
different compression inputs (the ROOT flag and the root counter). The tree views in
`Silmaril.Crypto.Blake3.Fold` keep the two stages apart by type of function, not by type of value.
-/

@[expose] public section

namespace Silmaril.Crypto.Blake3

/-- A 256-bit BLAKE3 value (a chaining value or a 32-byte root output). -/
abbrev O256 := BitVec 256

/-- Pack a CV, word `i` at bits `[32 i, 32 i + 32)`. -/
def CV.toO256 (cv : CV) : O256 :=
  cv[7].toBitVec ++ cv[6].toBitVec ++ cv[5].toBitVec ++ cv[4].toBitVec ++
    cv[3].toBitVec ++ cv[2].toBitVec ++ cv[1].toBitVec ++ cv[0].toBitVec

/-- Word `i` of a packed value (the inverse of `CV.toO256`). -/
def O256.word (o : O256) (i : Nat) : UInt32 := UInt32.ofBitVec (o.extractLsb' (32 * i) 32)

/-- Unpack into eight 32-bit words. -/
def O256.toCV (o : O256) : CV := Vector.ofFn fun i : Fin 8 => o.word i.val

end Silmaril.Crypto.Blake3
