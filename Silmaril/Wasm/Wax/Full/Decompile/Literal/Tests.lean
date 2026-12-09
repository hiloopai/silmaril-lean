module

public import Silmaril.Wasm.Wax.Full.Decompile.Literal.Thms

/-! # Downstream smoke check for `Decompile.Literal.Thms`

This module imports only the header, and restates its theorems at concrete widths. This shows
that the readers in their statements (`Tools.Wast.intLit?`, `Text.IN`, `Elab.Literal.int64?`,
`Resolve.intBits`, `Lower.negFits`) are available to importers. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Literal.Tests

open Silmaril.Wasm.Wax.Full.Decompile.Literal

example (b : BitVec 32) : Silmaril.Wasm.Tools.Wast.intLit? 32 (intSpelling b) = some b :=
  intLit_intSpelling (by decide) b

example (b : BitVec 64) : Silmaril.Wasm.Text.IN 64 (intSpelling b).toList b :=
  in_intSpelling (by decide) b

example (b : BitVec 32) : Silmaril.Wasm.Wax.Full.Resolve.intBits 32 (intSpelling b) = .ok b.toNat :=
  intBits_intSpelling (by decide) b

example (n : Nat) (h : n < 2 ^ 64) :
    Silmaril.Wasm.Wax.Full.Elab.Literal.int64? (toString n) = some n :=
  int64_repr h

example (b : BitVec 32) (h : b.toInt < 0) :
    Silmaril.Wasm.Wax.Full.Lower.negFits 32 (toString (-b.toInt).toNat) = true :=
  negFits_neg (by decide) (by decide) b h

end Silmaril.Wasm.Wax.Full.Decompile.Literal.Tests
