module

public import Silmaril.Wasm.Text.Values
import Silmaril.Proofs.Wasm.Text.MagBits

/-! # `Text.magBits` of an exactly representable hexadecimal float

These are printer-independent facts about the WebAssembly text format's float meaning
`Text.magBits t (.hex m e)`, the value `m · 2^e` rounded and packed by the Lean core IEEE model.
When that value is exactly a normal or subnormal float of `t`, `magBits` returns its bit
pattern without the sign:

* `floatFormat_facts`: the core formats of `f32` and `f64` have `exponBits t` exponent bits and
  `signifBits t` stored significand bits, and `t.width = 1 + exponBits t + signifBits t`;
* `magBits_hex_normal`: exponent field `x` (`1 ≤ x < 2^exponBits t - 1`) and fraction `f`
  give `x · 2^signifBits t + f`, when `m · 2^a = (2^signifBits t + f) · 2^b` and the exponents
  match (`hexp`);
* `magBits_hex_subnormal`: a nonzero fraction `f` at the minimum exponent gives `f`.

The hypotheses describe `m · 2^e` exactly, through scale factors `2^a` and `2^b`, so any spelling
of the value can use them. Users are the Binaryen printer proof (`WatSyntaxTotal.Float`) and the
decompiler's float readback.
-/

@[expose] public section

namespace Silmaril.Wasm.Text

/-- Format facts of a Wasm float type. -/
theorem floatFormat_facts (t : FloatType) :
    (floatFormat t).exponentBits = exponBits t ∧
      (floatFormat t).mantissaBitsWithoutImplicit = signifBits t ∧
      t.width = 1 + exponBits t + signifBits t :=
  Proofs.Wasm.Text.MagBits.fmt_facts t

/-- **A normal value** read by `magBits`. -/
theorem magBits_hex_normal (t : FloatType) {m x f : Nat} {e : Int} {a b : Nat}
    (hx1 : 1 ≤ x) (hx2 : x + 1 < 2 ^ exponBits t) (hf : f < 2 ^ signifBits t)
    (hrel : m * 2 ^ a = (2 ^ signifBits t + f) * 2 ^ b)
    (hexp : e + b = ((x : Int) - (2 ^ (exponBits t - 1) - 1 : Nat) - signifBits t) + a) :
    magBits t (.hex m e) = some (x * 2 ^ signifBits t + f) :=
  Proofs.Wasm.Text.MagBits.magBits_hex_normal t hx1 hx2 hf hrel hexp

/-- **A subnormal value** read by `magBits`. -/
theorem magBits_hex_subnormal (t : FloatType) {m f : Nat} {e : Int} {a b : Nat}
    (hf0 : f ≠ 0) (hf : f < 2 ^ signifBits t)
    (hrel : m * 2 ^ a = f * 2 ^ b) (hexp : e + b = (floatFormat t).minExponent + a) :
    magBits t (.hex m e) = some f :=
  Proofs.Wasm.Text.MagBits.magBits_hex_subnormal t hf0 hf hrel hexp

end Silmaril.Wasm.Text
