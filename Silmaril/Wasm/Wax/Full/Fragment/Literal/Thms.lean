module

public import Silmaril.Wasm.Wax.Full.Fragment.Literal.Defs
public import Silmaril.Wasm.Text.Values
import Silmaril.Proofs.Wasm.Wax.Full.Fragment.Literal

/-! # Literal-encoding agreement between the Wax Core Fragment and full Wax

For a literal text related to its value by the WebAssembly text format, at a given scalar
type, the fragment's `Elab.literal` and the full pipeline `Lower.const` → `Resolve.plain`
→ `Bridge.toCoreInstr` produce the same Core constant. Each side is computed from the
hypothesis; neither output is assumed.

**Integers** (`Text.UN N s n`: decimal or `0x` hexadecimal digits with `_` separators, the
Wax lexer's `int` token, value `n < 2^N`, `N` the type's width):
* `int_agrees`: `s` encodes `intConst (ofNat n)` on both sides;
* `neg_int_agrees`: for `-s`, the full compiler folds iff `Lower.negFits` holds, which is
  `n ≤ 2^(N-1)`. The fragment makes the same choice. When folded, both emit
  `intConst (ofInt (-n))`. Otherwise both emit `intConst 0; intConst (ofNat n); sub`.

**Floats** (`Text.FN t x b`, the WAT float relation, for `x` the literal or `-` and the
literal), `float_agrees`: both emit `floatConst b`, provided the full compiler's fast reader
`Wast.floatLitFast?` accepts `x`; that reader is sound for `Text.FN`.

**Exclusions** (not covered here):
* **Typing:** which scalar type each compiler gives a literal. That is the expression layer
  (`TypedAs`).
* **Out of range:** integer texts outside `UN` at the type (`n ≥ 2^N`). The fragment rejects
  them; the full compiler's `intLit?` is not characterized there.
* **Float edge cases:** floats where `floatLitFast?` returns `none`, and the reference-only
  float reading `Resolve.referenceFloatBits?` (overflow to infinity, masked NaN payloads),
  which the fragment rejects (`tests/wax/wax-full.xfail.txt`).
* **Other literals:** character, string and `v128` literals.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Fragment.Literal

open Silmaril.Wasm

/-- The fragment reads a WAT-valid unsigned literal as its value. -/
theorem intValue_of_UN {N : Nat} {s : String} {n : Nat} (h : Text.UN N s.toList n) :
    Wax.Elab.intValue s = n :=
  Proofs.intValue_of_UN h

/-- The full typer's `Int64.of_string` reading agrees, up to 64 bits. -/
theorem int64?_of_UN {N : Nat} {s : String} {n : Nat} (h : Text.UN N s.toList n) (hN : N ≤ 64) :
    Full.Elab.Literal.int64? s = some n :=
  Proofs.int64?_of_UN h hN

/-- The full resolver's `iN` reading of an unsigned literal. -/
theorem intLit?_of_UN {N : Nat} {s : String} {n : Nat} (h : Text.UN N s.toList n) :
    Tools.Wast.intLit? N s = some (BitVec.ofNat N n) :=
  Proofs.intLit?_of_UN h

/-- The full resolver's `iN` reading of a negated literal within the signed range. -/
theorem intLit?_neg {N : Nat} {s : String} {n : Nat} (h : Text.UN N s.toList n)
    (hn : n ≤ 2 ^ (N - 1)) :
    Tools.Wast.intLit? N ("-" ++ s) = some (BitVec.ofInt N (-(n : Int))) :=
  Proofs.intLit?_neg h hn

/-- `Lower.negFits` is the signed-range test on the literal's value. -/
theorem negFits_iff (it : IntType) {s : String} {n : Nat} (h : Text.UN it.width s.toList n) :
    Lower.negFits it.width s = decide (n ≤ 2 ^ (it.width - 1)) :=
  Proofs.negFits_iff it h

/-- **Integer literals agree.** -/
theorem int_agrees (env : Wax.Elab.Env) (st : Wax.Elab.St) (renv : Resolve.Env)
    (ls : Resolve.Labels) (it : IntType) {s : String} {n : Nat}
    (h : Text.UN it.width s.toList n) :
    fragLit (.num (.int it)) false s false env st =
        some ([.intConst it (BitVec.ofNat it.width n)], st) ∧
      fullLitCore renv ls (intFull it) s = some (.intConst it (BitVec.ofNat it.width n)) :=
  ⟨Proofs.frag_int env st it h, Proofs.full_int renv ls it h⟩

/-- **Negated integer literals agree**, on the folding decision and on the code. -/
theorem neg_int_agrees (env : Wax.Elab.Env) (st : Wax.Elab.St) (renv : Resolve.Env)
    (ls : Resolve.Labels) (it : IntType) {s : String} {n : Nat}
    (h : Text.UN it.width s.toList n) :
    (n ≤ 2 ^ (it.width - 1) →
      Lower.negFits it.width s = true ∧
      fragLit (.num (.int it)) false s true env st =
        some ([.intConst it (BitVec.ofInt it.width (-(n : Int)))], st) ∧
      fullLitCore renv ls (intFull it) ("-" ++ s) =
        some (.intConst it (BitVec.ofInt it.width (-(n : Int))))) ∧
    (2 ^ (it.width - 1) < n →
      Lower.negFits it.width s = false ∧
      fragLit (.num (.int it)) false s true env st =
        some ([.intConst it 0, .intConst it (BitVec.ofNat it.width n), .intBinOp it .sub], st) ∧
      fullNegWrapCore renv ls (intFull it) s =
        some [.intConst it 0, .intConst it (BitVec.ofNat it.width n), .intBinOp it .sub]) := by
  refine ⟨fun hn => ⟨?_, Proofs.frag_int_neg_fits env st it h hn, Proofs.full_int_neg renv ls it h hn⟩,
    fun hn => ⟨?_, Proofs.frag_int_neg_wraps env st it h hn, Proofs.full_int_neg_wraps renv ls it h⟩⟩
  · rw [negFits_iff it h]; simp [hn]
  · rw [negFits_iff it h]; simp; omega

/-- **Float literals agree** where the text relation is proved and the full fast reader
accepts the text. -/
theorem float_agrees (env : Wax.Elab.Env) (st : Wax.Elab.St) (renv : Resolve.Env)
    (ls : Resolve.Labels) (ft : FloatType) (isFloat neg : Bool) {s : String}
    {b b' : BitVec ft.width} (h : Text.FN ft (if neg then "-" ++ s else s).toList b)
    (hf : Tools.Wast.floatLitFast? ft (if neg then "-" ++ s else s) = some b') :
    fragLit (.num (.float ft)) isFloat s neg env st = some ([.floatConst ft b], st) ∧
      fullLitCore renv ls (floatFull ft) (if neg then "-" ++ s else s) =
        some (.floatConst ft b) :=
  ⟨Proofs.frag_float env st ft isFloat neg h, Proofs.full_float renv ls ft h hf⟩

end Silmaril.Wasm.Wax.Full.Fragment.Literal
