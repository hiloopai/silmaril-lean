module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Thms
public import Silmaril.Wasm.Binaryen.Toolkit.WatParse

public section

namespace Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.FloatParse

open Silmaril Silmaril.Wasm Silmaril.Wasm.Text Silmaril.Wasm.Binaryen.Toolkit.Wat

/-- A list whose members all equal `a`, and which contains `a`, has head `a`. -/
theorem head?_of_unique {α : Type} {l : List α} {a : α} (hm : a ∈ l) (hu : ∀ x ∈ l, x = a) :
    l.head? = some a := by
  cases l with
  | nil => simp at hm
  | cons x xs => simp [hu x (List.mem_cons_self ..)]

theorem parseFloat_f32 (bits : BitVec 32) :
    parseFloat? .f32 (K (Silmaril.Wasm.Wat.Print.f32Bits bits)) = some bits := by
  unfold parseFloat?
  exact head?_of_unique (ValuesExamples.fn_iff.mp (Total.f32Bits_FN bits))
    fun x hx => (Total.f32Bits_FN_iff bits x).mp (ValuesExamples.fn_iff.mpr hx)

theorem parseFloat_f64 (bits : BitVec 64) :
    parseFloat? .f64 (K (Silmaril.Wasm.Wat.Print.f64Bits bits)) = some bits := by
  unfold parseFloat?
  exact head?_of_unique (ValuesExamples.fn_iff.mp (Total.f64Bits_FN bits))
    fun x hx => (Total.f64Bits_FN_iff bits x).mp (ValuesExamples.fn_iff.mpr hx)


theorem fuel_nil' (a b : Nat) : parseInstructionsFuel? (1 + a + 1 + b) [] = some [] := by
  rw [show 1 + a + 1 + b = (1 + a + b) + 1 by omega]
  rfl

theorem f32Const_parse (bits : BitVec 32) :
    parseInstructions? [K "f32.const", K (Silmaril.Wasm.Wat.Print.f32Bits bits)] =
      some [.floatConst .f32 bits] := by
  simp [parseInstructions?, parseInstructionsFuel?, parseFloat_f32, fuel_nil']
  rfl

theorem f64Const_parse (bits : BitVec 64) :
    parseInstructions? [K "f64.const", K (Silmaril.Wasm.Wat.Print.f64Bits bits)] =
      some [.floatConst .f64 bits] := by
  simp [parseInstructions?, parseInstructionsFuel?, parseFloat_f64, fuel_nil']
  rfl

theorem floatBits_f32 (bits : BitVec 32) :
    floatBitsSyntax? .f32 bits = some (K (Silmaril.Wasm.Wat.Print.f32Bits bits)) := by
  unfold floatBitsSyntax?
  simp [ValuesExamples.fn_iff.mp (Total.f32Bits_FN bits)]

theorem floatBits_f64 (bits : BitVec 64) :
    floatBitsSyntax? .f64 bits = some (K (Silmaril.Wasm.Wat.Print.f64Bits bits)) := by
  unfold floatBitsSyntax?
  simp [ValuesExamples.fn_iff.mp (Total.f64Bits_FN bits)]

theorem f32Const_roundTrip (bits : BitVec 32) :
    instructionSyntax? (.floatConst .f32 bits) =
        some [K "f32.const", K (Silmaril.Wasm.Wat.Print.f32Bits bits)] ∧
      parseInstructions? [K "f32.const", K (Silmaril.Wasm.Wat.Print.f32Bits bits)] =
        some [.floatConst .f32 bits] := by
  refine ⟨?_, f32Const_parse bits⟩
  simp [instructionSyntax?, floatBits_f32]

theorem f64Const_roundTrip (bits : BitVec 64) :
    instructionSyntax? (.floatConst .f64 bits) =
        some [K "f64.const", K (Silmaril.Wasm.Wat.Print.f64Bits bits)] ∧
      parseInstructions? [K "f64.const", K (Silmaril.Wasm.Wat.Print.f64Bits bits)] =
        some [.floatConst .f64 bits] := by
  refine ⟨?_, f64Const_parse bits⟩
  simp [instructionSyntax?, floatBits_f64]

end Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.FloatParse
