module

public import Silmaril.Wasm.Wax.Full.Decompile.Convert.Defs

@[expose] public section

/-! # The decompiler's integer literal spelling

`Convert.intLit` writes an integer constant with bits `b` as a non-negative decimal literal,
or as `-n` for a negative signed value. The lowering folds `-` of a literal into one constant
whose text is `"-" ++ n` (`Lower.Body`, `neg_int_const_fits`). `intSpelling b` is that text:
the literal the Wax compiler hands to the resolver for the constant the decompiler wrote. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Literal

/-- The decimal text of an `N`-bit integer constant: its signed value in decimal. -/
def intSpelling {N : Nat} (b : BitVec N) : String :=
  if b.toInt < 0 then "-" ++ toString (-b.toInt).toNat else toString b.toInt.toNat

end Silmaril.Wasm.Wax.Full.Decompile.Literal
