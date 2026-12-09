module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatSpellingPrinter.Thms

@[expose] public section

/-! # The decompiler's float constant as a Wax text instruction, both widths

* `fconst t b`: the text constant `T.const <spelling t b>`, as lowering emits it.
* `fconstKw t`: its keyword, `f32.const` or `f64.const`.
* `lineText d t b`: its rendered `.plain` line at depth `d`.
* `floatWords`: the word layout of a float constant's `.plain` line. `FlatLineLex.straightWords`
  has no float case.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.FloatConstLine

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

/-- The keyword of a float constant. -/
def fconstKw : FloatType → String
  | .f32 => "f32.const"
  | .f64 => "f64.const"

/-- The decompiler's float constant as a text constant. -/
def fconst (t : FloatType) (b : BitVec t.width) : Target.TConst :=
  match t with
  | .f32 => .f32 (FloatSpellingPrinter.spelling .f32 b)
  | .f64 => .f64 (FloatSpellingPrinter.spelling .f64 b)

/-- The words of a float constant's `.plain` line. -/
def floatWords : Target.TInstr → List String
  | .const (.f32 s) => ["f32.const", s]
  | .const (.f64 s) => ["f64.const", s]
  | _ => []

/-- The rendered `.plain` line of a float constant at depth `d`. -/
def lineText (d : Nat) (t : FloatType) (b : BitVec t.width) : String :=
  (⟨d, fconstKw t ++ " " ++ FloatSpellingPrinter.spelling t b⟩ : Wat.Line).render ++ "\n"

end Silmaril.Wasm.Wax.Full.Decompile.Param.FloatConstLine
