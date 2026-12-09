module

public import Silmaril.Wasm.Wax.Full.Decompile.Literal.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Lane.Defs
public import Silmaril.Wasm.Wax.Full.Elab.Literal.Defs
public import Silmaril.Wasm.Tools.Wast.Json.Defs
public import Silmaril.Wasm.Text.Values
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Literal

@[expose] public section

/-! # Integer literal readback in the compile direction, for every value

Two kinds of statement, kept apart:

* **The decompiler's 32-bit output.** `intLit_i32` is the defining equation of `Convert.intLit`
  at `i32`: the decimal `n` for a non-negative signed value, `-n` (a `-` node over the literal)
  for a negative one. It is stated for `i32` only.
* **Generic width `N`.** `intSpelling b` is the constant text for `b : BitVec N`: the decimal
  signed value. For `i32`, it is the text the lowering's literal fold produces from what
  `intLit_i32` writes. The following hold for every `N > 0`:
  - `in_intSpelling`: the text format's `iN` relation holds between `intSpelling b` and `b`;
  - `intLit_intSpelling`: the resolver's reader `Tools.Wast.intLit?` returns `b`;
  - `intBits_intSpelling`: `Resolve.intBits` returns `b.toNat`;
  - `int64_repr` (any `n < 2^64`): the lowering's reader `Elab.Literal.int64?` reads
    `toString n` as `n`;
  - `negFits_neg` (`0 < N ≤ 64`): the folding guard `Lower.negFits N` succeeds on the magnitude of
    every negative `b`.

**What `negFits_neg` does not prove.** It proves only that the production guard succeeds. The
guard is consumed in the `.unOp` case of `Lower.lowerDescWith` (`Compile/Lower/Body/Defs.lean`,
upstream's `neg_int_const_fits`): `if fits then return [const ty ("-" ++ n)]`. No equation lemma for
that case exists yet. So the statement that `lowerModule` reaches it and emits that constant is a
future composition. It needs that equation lemma, with the operand typed `i32`, and a reducible
path through the `partial` traversals of `Lower.lowerModule`. The same holds for the parser
reading the rendered digits. See `docs/projects/wasm-wax-decompile.md`.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Literal

/-- The defining equation of `Convert.intLit` at `i32` (this width only): the decimal signed
value, as a `-` node over the magnitude when negative. -/
theorem intLit_i32 (b : BitVec 32) :
    Convert.intLit .i32 b =
      if b.toInt < 0 then Convert.mk (.unOp (Convert.L .neg)
        (Convert.mk (.int (toString (-b.toInt).toNat))))
      else Convert.mk (.int (toString b.toInt.toNat)) := rfl

/-- The text format's `iN` relation holds between the spelling and the bits. -/
theorem in_intSpelling {N : Nat} (hN : 0 < N) (b : BitVec N) :
    Silmaril.Wasm.Text.IN N (intSpelling b).toList b :=
  Proofs.Wasm.Wax.Full.Decompile.Literal.in_intSpelling hN b

/-- **Resolver readback.** `intLit?` reads the spelling of `b` as `b`. -/
theorem intLit_intSpelling {N : Nat} (hN : 0 < N) (b : BitVec N) :
    Silmaril.Wasm.Tools.Wast.intLit? N (intSpelling b) = some b :=
  Proofs.Wasm.Wax.Full.Decompile.Literal.intLit_intSpelling hN b

/-- The resolver's constant reader returns the bits of `b`. -/
theorem intBits_intSpelling {N : Nat} (hN : 0 < N) (b : BitVec N) :
    Silmaril.Wasm.Wax.Full.Resolve.intBits N (intSpelling b) = .ok b.toNat :=
  Proofs.Wasm.Wax.Full.Decompile.Literal.intBits_intSpelling hN b

/-- **Lowering's reader.** `Elab.Literal.int64?` reads the decimal spelling of `n < 2^64`. -/
theorem int64_repr {n : Nat} (h : n < 2 ^ 64) : Elab.Literal.int64? (toString n) = some n :=
  Proofs.Wasm.Wax.Full.Decompile.Literal.int64_repr h

/-- A decimal magnitude within i32's unsigned range remains a flexible number literal. -/
theorem intType_toString_of_le_i32 {n : Nat} (h : n ≤ 0xFFFFFFFF) :
    Elab.Literal.intType (toString n) = .number := by
  unfold Elab.Literal.intType
  rw [int64_repr (by omega)]
  simp [h]

/-- **The folding guard succeeds.** `Lower.negFits N` holds on the magnitude of every negative
`N`-bit value, `0 < N ≤ 64`. This is the guard of the `-literal` fold in `Lower.lowerDescWith`;
that the fold branch then emits `const ty ("-" ++ n)` is not stated here. -/
theorem negFits_neg {N : Nat} (hN : 0 < N) (hN64 : N ≤ 64) (b : BitVec N) (hneg : b.toInt < 0) :
    Lower.negFits N (toString (-b.toInt).toNat) = true :=
  Proofs.Wasm.Wax.Full.Decompile.Literal.negFits_neg hN hN64 b hneg

end Silmaril.Wasm.Wax.Full.Decompile.Literal
