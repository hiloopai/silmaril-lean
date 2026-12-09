module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.StraightBody.Thms
public meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
public meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.StraightBody.Defs

/-! # Straight-line arithmetic bodies: witness

The module Wax's `compileWat` output reads as (`Wax.Full.CoreWat.Arith`): types `() → i32`,
`() → i64`, `() → f64` and four exported functions with straight-line bodies:
`i32.const 40 i32.const 2 i32.add`; `i32.const 7 i32.const 3 i32.sub i32.const 2 i32.mul`;
`i64.const 0xFFFFFFFFFFFFFFFF i64.const 0x8000000000000000 i64.mul`; and
`f64.const 1.5 f64.const -0.0 f64.sub`. A kernel-checked theorem gives the round trip through
canonical Core WAT with exact `Core` equality; `#guard` pins the rendered text and each body. -/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.StraightBodyExample

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

def decls : List NumericDecl :=
  [([], [.num (.int .i32)]), ([], [.num (.int .i64)]), ([], [.num (.float .f64)])]

def funcs : List Func :=
  [⟨⟨⟨0, by decide⟩⟩, [], [.intConst .i32 40, .intConst .i32 2, .intBinOp .i32 .add]⟩,
   ⟨⟨⟨0, by decide⟩⟩, [], [.intConst .i32 7, .intConst .i32 3, .intBinOp .i32 .sub,
     .intConst .i32 2, .intBinOp .i32 .mul]⟩,
   ⟨⟨⟨1, by decide⟩⟩, [], [.intConst .i64 0xFFFFFFFFFFFFFFFF, .intConst .i64 0x8000000000000000,
     .intBinOp .i64 .mul]⟩,
   ⟨⟨⟨2, by decide⟩⟩, [], [.floatConst .f64 0x3FF8000000000000,
     .floatConst .f64 0x8000000000000000, .floatBinOp .f64 .sub]⟩]

def exports : List Export :=
  [⟨"answer", .func ⟨⟨0, by decide⟩⟩⟩, ⟨"chain", .func ⟨⟨1, by decide⟩⟩⟩,
   ⟨"wrap", .func ⟨⟨2, by decide⟩⟩⟩, ⟨"half", .func ⟨⟨3, by decide⟩⟩⟩]

def module : Wasm.Module :=
  typeImportsMemoriesGlobalsFuncsExportsModule decls [] [] [] funcs exports

theorem module_member : StraightFunctionsExports module := by
  refine ⟨decls, [], [], [], funcs, exports, ?_, by simp, by simp, by simp, ?_, ?_, rfl⟩
  · intro d hd
    simp only [decls, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact ⟨by simp, fun t ht => by simp at ht; subst ht; exact .i32, by decide, by decide⟩
    · exact ⟨by simp, fun t ht => by simp at ht; subst ht; exact .i64, by decide, by decide⟩
    · exact ⟨by simp, fun t ht => by simp at ht; subst ht; exact .f64, by decide, by decide⟩
  · intro f hf
    simp only [funcs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;>
      refine ⟨rfl, fun i hi => ?_, _, rfl⟩ <;>
      simp at hi <;>
      rcases hi with rfl | rfl | rfl | rfl | rfl <;> constructor
  · intro e he
    simp only [exports, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> exact ⟨by decide, trivial⟩

/-- Kernel-checked round trip through rendered WAT text. -/
theorem module_canonicalReadback : canonicalReadback? module = some module :=
  straightFunctionsExports_canonicalReadback module_member

/-- An instruction's tag and raw bits, for the pins below (`Instr` has no `BEq`). -/
def instrPin : Instr → String
  | .intConst .i32 b => s!"i32 {b.toNat}"
  | .intConst .i64 b => s!"i64 {b.toNat}"
  | .floatConst .f32 b => s!"f32 {b.toNat}"
  | .floatConst .f64 b => s!"f64 {b.toNat}"
  | i => (Text.Core.nullaryName i).getD "?"

/- Executable pins. -/
#guard (moduleSyntax? module).bind Binaryen.Toolkit.renderWatDocument? ==
  some ("(module (type (func (param) (result i32))) (type (func (param) (result i64))) " ++
    "(type (func (param) (result f64))) " ++
    "(func (type 0) (local) i32.const 40 i32.const 2 i32.add) " ++
    "(func (type 0) (local) i32.const 7 i32.const 3 i32.sub i32.const 2 i32.mul) " ++
    "(func (type 1) (local) i64.const 18446744073709551615 i64.const 9223372036854775808 " ++
    "i64.mul) " ++
    "(func (type 2) (local) f64.const 0x1.8p+0 f64.const -0x0p+0 f64.sub) " ++
    "(export \"answer\" (func 0)) (export \"chain\" (func 1)) (export \"wrap\" (func 2)) " ++
    "(export \"half\" (func 3)))")
#guard (canonicalReadback? module).map (·.types) == some module.types
#guard (canonicalReadback? module).map (·.exports) == some exports
#guard (canonicalReadback? module).map (·.funcs.map (·.type)) == some (funcs.map (·.type))
#guard (canonicalReadback? module).map (·.funcs.map (·.body.map instrPin)) ==
  some [["i32 40", "i32 2", "i32.add"], ["i32 7", "i32 3", "i32.sub", "i32 2", "i32.mul"],
    ["i64 18446744073709551615", "i64 9223372036854775808", "i64.mul"],
    ["f64 4609434218613702656", "f64 9223372036854775808", "f64.sub"]]
#guard (canonicalReadback? module).map (·.funcs.map (·.body.map instrPin)) !=
  some (funcs.map (·.body.reverse.map instrPin))

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.StraightBodyExample
