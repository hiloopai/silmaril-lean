module

public import Silmaril.Crypto.Blake3.O256.Defs
public import Silmaril.Prelude.PackedNat.Defs

/-! # 256-bit BLAKE3 values as packed numbers

`O256` is `BitVec 256`, and `Packed256` (`Silmaril.PackedNat 256`) holds the same number:
`O256.toPacked` and `O256.ofPacked` change only the wrapper, and word `i` of a chaining value is
lane `i` of width 32 (`O256.toNat_word`, `CV.getLane_toPacked`). This bridge lives in `Crypto`
because `Prelude` does not import `Crypto`.
-/

@[expose] public section

namespace Silmaril.Crypto.Blake3

/-- The number of a 256-bit value as a `Packed256`. -/
def O256.toPacked (o : O256) : Packed256 := PackedNat.ofBitVec o

/-- The 256-bit value of a `Packed256`. -/
def O256.ofPacked (x : Packed256) : O256 := x.toBitVec

/-- A chaining value packed with word `i` in bits `[32 i, 32 i + 32)` (as `CV.toO256`). -/
def CV.toPacked (cv : CV) : Packed256 := (CV.toO256 cv).toPacked

/-- The chaining value whose word `i` is lane `i` of width 32. -/
def CV.ofPacked (x : Packed256) : CV := (O256.ofPacked x).toCV

end Silmaril.Crypto.Blake3
