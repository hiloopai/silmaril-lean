module

public import Silmaril.Wasm.Wax.Full.Render.Defs

@[expose] public section

/-! # The scalars of a rendered string literal

`Render.stringLit bytes` prints each byte as one chunk:

* a printable ASCII byte other than `"` and `\` (`Verbatim`) as that character;
* every other byte (`"`, `\`, control bytes, `DEL` and every byte `≥ 0x80`, hence every
  non-ASCII UTF-8 byte) as `\xHL`, with lowercase hexadecimal digits `H = b / 16` and
  `L = b % 16`.

`chunk b` is that chunk as a list of scalars and `body bytes` the scalars between the quotes.
These are the readable statement-side names. `LexInt.StringLit.Thms` proves that they are
exactly the production printer's output (`stringLit_toList`) and that the production lexer reads
them back as the original bytes.
-/

namespace Silmaril.Wasm.Wax.Full.LexInt.StringLit

open Silmaril.Wasm.Wax.Full

/-- `Render.stringLit` writes `b` as itself: printable ASCII other than `"` and `\`. -/
def Verbatim (b : UInt8) : Bool := b != 0x22 && b != 0x5C && 0x20 ≤ b && b < 0x7F

/-- The scalars `Render.stringLit` writes for byte `b`. -/
def chunk (b : UInt8) : List Char :=
  if Verbatim b then [Char.ofNat b.toNat]
  else ['\\', 'x', Nat.digitChar (b.toNat / 16), Nat.digitChar (b.toNat % 16)]

/-- The scalars between the quotes of `Render.stringLit bytes`. -/
def body (bytes : List UInt8) : List Char := bytes.flatMap chunk

end Silmaril.Wasm.Wax.Full.LexInt.StringLit
