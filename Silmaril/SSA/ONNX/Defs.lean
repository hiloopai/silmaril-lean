module

public import Silmaril.Logic.Algebraic.ManySorted.Defs

/-! # Named operation signatures for the ONNX term layer -/

@[expose] public section

namespace Silmaril.SSA.ONNX

open Silmaril.Logic.Algebraic

/-- Each operation symbol is a key admitted at its ordered input sorts and single result sort.
The many-sorted institution supplies the terms, equations, interpretations, and reducts. -/
def operatorSignature {S Key : Type}
    (supports : Key → List S → S → Prop) : ManySorted.Signature S where
  operations _ inputs output := { key : Key // supports key (List.ofFn inputs) output }

end Silmaril.SSA.ONNX
