module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Thms
public import Silmaril.Wasm.Binaryen.Toolkit.WatParse
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.FloatParse

/-! # WAT L2: parser inverse for float constants (instruction level)

The production executable parser `Wat.parseInstructions?` reads the canonical spelling of
every `f32`/`f64` constant back as **exactly the same bits**: signed zero, infinities, NaN with
every sign and payload, subnormals and normals. The spelling is `Wat.Print.f32Bits` /
`f64Bits`, the text `instructionSyntax?` emits (`f32Const_roundTrip`, `f64Const_roundTrip`).

The parser's float step takes the first candidate of `ValuesExamples.fnCands`, the decision
procedure for the grammar's float literal relation `FN` (`fn_iff`). The canonical spelling
denotes only its own bits (`Total.f32Bits_FN_iff`), so that candidate is the bits.

**Scope.** Instruction level only. Module-level parser completeness is not claimed here.
-/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm Silmaril.Wasm.Text

theorem f32Const_instruction_parser_inverse (bits : BitVec 32) :
    parseInstructions? [K "f32.const", K (Silmaril.Wasm.Wat.Print.f32Bits bits)] =
      some [.floatConst .f32 bits] :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.FloatParse.f32Const_parse bits

theorem f64Const_instruction_parser_inverse (bits : BitVec 64) :
    parseInstructions? [K "f64.const", K (Silmaril.Wasm.Wat.Print.f64Bits bits)] =
      some [.floatConst .f64 bits] :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.FloatParse.f64Const_parse bits

/-- The renderer's float instruction, read back by the production parser. -/
theorem f32Const_roundTrip (bits : BitVec 32) :
    instructionSyntax? (.floatConst .f32 bits) =
        some [K "f32.const", K (Silmaril.Wasm.Wat.Print.f32Bits bits)] ∧
      parseInstructions? [K "f32.const", K (Silmaril.Wasm.Wat.Print.f32Bits bits)] =
        some [.floatConst .f32 bits] :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.FloatParse.f32Const_roundTrip bits

theorem f64Const_roundTrip (bits : BitVec 64) :
    instructionSyntax? (.floatConst .f64 bits) =
        some [K "f64.const", K (Silmaril.Wasm.Wat.Print.f64Bits bits)] ∧
      parseInstructions? [K "f64.const", K (Silmaril.Wasm.Wat.Print.f64Bits bits)] =
        some [.floatConst .f64 bits] :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.FloatParse.f64Const_roundTrip bits

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
