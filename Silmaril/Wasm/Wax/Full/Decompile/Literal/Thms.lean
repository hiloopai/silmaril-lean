module

public import Silmaril.Wasm.Wax.Full.Decompile.Literal.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Lane.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Literal

@[expose] public section

/-! # Integer literals survive decompile → compile, for every value

The decompiler writes an `N`-bit integer constant with bits `b` (`Convert.intLit`) as the
decimal literal `n`, or as `-n` for a negative signed value. Two production readers meet it
on the way back:

* the lowering's literal reader `Elab.Literal.int64?`, through `Lower.negFits`, decides that
  `-n` folds into one constant. `negFits_neg` shows that it always does, for `N ≤ 64`;
* the resolver reads the constant's text with `Tools.Wast.intLit?`, which is sound for the
  text format's `iN` relation. `intLit_intSpelling` and `intBits_intSpelling` show that it reads
  exactly `b` back.

These are the literal facts of the compile direction. They hold for all `b`, with no fixture
or decision procedure. Whether the full parser reads the rendered digits as that `int`
literal, and whether the lowering reaches its constant case, are separate stages; see
`docs/projects/wasm-wax-decompile.md`.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Literal

/-- What `Convert.intLit` writes for a 32-bit constant: `intSpelling`'s digits, under `-` when
negative. -/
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

/-- **Negative literals fold.** The lowering folds `-n` into one constant for every negative
`N`-bit value, `N ≤ 64`. -/
theorem negFits_neg {N : Nat} (hN : 0 < N) (hN64 : N ≤ 64) (b : BitVec N) (hneg : b.toInt < 0) :
    Lower.negFits N (toString (-b.toInt).toNat) = true :=
  Proofs.Wasm.Wax.Full.Decompile.Literal.negFits_neg hN hN64 b hneg

end Silmaril.Wasm.Wax.Full.Decompile.Literal
