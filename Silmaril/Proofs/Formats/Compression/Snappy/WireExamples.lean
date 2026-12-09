module

public import Silmaril.Formats.Compression.Snappy.Wire.Defs
import Silmaril.Formats.Compression.Snappy.Wire.Thms
import all Init.Data.Array.Basic

/-! Kernel-checked upstream blocks. `Array.appendList`, used by literal
expansion, is unexposed in core; `import all` makes its body reducible. -/

public section

namespace Silmaril.Proofs.Formats.Compression.Snappy.WireExamples

open Silmaril.Formats.Compression.Snappy

private def decodesTo (limit : Nat) (stored out : List UInt8) : Bool :=
  match decode limit stored with
  | .ok result => decide (result = out)
  | .error _ => false

private theorem of_decodesTo {limit : Nat} {stored out : List UInt8}
    (check : decodesTo limit stored out = true) : Wire.Decodes stored out := by
  unfold decodesTo at check
  split at check
  · rename_i result decoded
    have same : result = out := of_decide_eq_true check
    subst same
    exact (Wire.decode_decodes decoded).1
  · exact absurd check Bool.false_ne_true

theorem repeat70 : Wire.Decodes [0x46, 0, 0x61, 0xfe, 1, 0, 5, 1] (List.replicate 70 0x61) :=
  of_decodesTo (limit := 70) (by decide +kernel)

theorem binary80 :
    Wire.Decodes ([0x50, 0xf0, 0x4f] ++ (List.range 80).map UInt8.ofNat) ((List.range 80).map UInt8.ofNat) :=
  of_decodesTo (limit := 80) (by decide +kernel)

end Silmaril.Proofs.Formats.Compression.Snappy.WireExamples
