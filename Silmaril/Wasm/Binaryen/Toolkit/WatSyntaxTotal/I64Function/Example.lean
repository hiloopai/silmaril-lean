module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.I64Function.Thms
public meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
public meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.I64Function.Defs

/-! # Mixed `i64`, `f32` and `i32` constant functions: witness

Types `() → i64`, `() → f32`, `() → i32`; a mutable `i64` global; six functions: four `i64.const`
bodies at the boundaries `0`, `0x7FFFFFFFFFFFFFFF`, `0x8000000000000000`, `0xFFFFFFFFFFFFFFFF`,
then an `f32.const` with bits `0xFF800001` (negative NaN, payload 1) and `i32.const 7`; and an
export of each function and of the global. A kernel-checked theorem gives the round trip through
canonical Core WAT with exact `Core` equality; `#guard` pins the rendered text and the bodies' bits
in order. -/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.I64FunctionExample

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

def decls : List NumericDecl :=
  [([], [.num (.int .i64)]), ([], [.num (.float .f32)]), ([], [.num (.int .i32)])]

def globals : List Global :=
  [⟨⟨.var, .num (.int .i64)⟩, [.intConst .i64 0xFFFFFFFFFFFFFFFF]⟩]

def funcs : List Func :=
  [i64ConstFunction ⟨⟨0, by decide⟩⟩ 0,
   i64ConstFunction ⟨⟨0, by decide⟩⟩ 0x7FFFFFFFFFFFFFFF,
   i64ConstFunction ⟨⟨0, by decide⟩⟩ 0x8000000000000000,
   i64ConstFunction ⟨⟨0, by decide⟩⟩ 0xFFFFFFFFFFFFFFFF,
   floatConstFunction ⟨⟨1, by decide⟩⟩ .f32 (0xFF800001 : BitVec 32),
   i32ConstFunction ⟨⟨2, by decide⟩⟩ 7]

def exports : List Export :=
  [⟨"zero", .func ⟨⟨0, by decide⟩⟩⟩, ⟨"max", .func ⟨⟨1, by decide⟩⟩⟩,
   ⟨"min", .func ⟨⟨2, by decide⟩⟩⟩, ⟨"all_ones", .func ⟨⟨3, by decide⟩⟩⟩,
   ⟨"nan", .func ⟨⟨4, by decide⟩⟩⟩, ⟨"seven", .func ⟨⟨5, by decide⟩⟩⟩,
   ⟨"counter", .global ⟨⟨0, by decide⟩⟩⟩]

def module : Wasm.Module :=
  typeImportsMemoriesGlobalsFuncsExportsModule decls [] [] globals funcs exports

theorem module_member : NumFunctionsExports module := by
  refine ⟨decls, [], [], globals, funcs, exports, ?_, by simp, by simp, ?_, ?_, ?_, rfl⟩
  · intro d hd
    simp only [decls, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact ⟨by simp, fun t ht => by simp at ht; subst ht; exact .i64, by decide, by decide⟩
    · exact ⟨by simp, fun t ht => by simp at ht; subst ht; exact .f32, by decide, by decide⟩
    · exact ⟨by simp, fun t ht => by simp at ht; subst ht; exact .i32, by decide, by decide⟩
  · intro g hg
    simp only [globals, List.mem_cons, List.not_mem_nil, or_false] at hg
    subst hg
    exact .inr (.inl ⟨rfl, _, rfl⟩)
  · intro f hf
    simp only [funcs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inr ⟨_, _, _, rfl, rfl⟩
    · exact .inr ⟨_, _, _, rfl, rfl⟩
    · exact .inr ⟨_, _, _, rfl, rfl⟩
    · exact .inr ⟨_, _, _, rfl, rfl⟩
    · exact .inl (.inr ⟨_, _, _, _, rfl, rfl⟩)
    · exact .inl (.inl ⟨_, _, _, rfl, rfl⟩)
  · intro e he
    simp only [exports, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, trivial⟩

/-- Kernel-checked round trip through rendered WAT text. -/
theorem module_canonicalReadback : canonicalReadback? module = some module :=
  numFunctionsExports_canonicalReadback module_member

/-- A body's type tag and raw bits, for the pins below (`Instr` has no `BEq`). -/
def bodyBits : Func → Option (String × Nat)
  | ⟨_, [], [.intConst .i32 b]⟩ => some ("i32", b.toNat)
  | ⟨_, [], [.intConst .i64 b]⟩ => some ("i64", b.toNat)
  | ⟨_, [], [.floatConst .f32 b]⟩ => some ("f32", b.toNat)
  | ⟨_, [], [.floatConst .f64 b]⟩ => some ("f64", b.toNat)
  | _ => none

/- Executable pins. -/
#guard (moduleSyntax? module).bind Binaryen.Toolkit.renderWatDocument? ==
  some ("(module (type (func (param) (result i64))) " ++
    "(type (func (param) (result f32))) (type (func (param) (result i32))) " ++
    "(global (mut i64) i64.const 18446744073709551615) " ++
    "(func (type 0) (local) i64.const 0) " ++
    "(func (type 0) (local) i64.const 9223372036854775807) " ++
    "(func (type 0) (local) i64.const 9223372036854775808) " ++
    "(func (type 0) (local) i64.const 18446744073709551615) " ++
    "(func (type 1) (local) f32.const -nan:0x1) " ++
    "(func (type 2) (local) i32.const 7) " ++
    "(export \"zero\" (func 0)) (export \"max\" (func 1)) (export \"min\" (func 2)) " ++
    "(export \"all_ones\" (func 3)) (export \"nan\" (func 4)) (export \"seven\" (func 5)) " ++
    "(export \"counter\" (global 0)))")
#guard (canonicalReadback? module).map (·.types) == some module.types
#guard (canonicalReadback? module).map (·.exports) == some exports
#guard (canonicalReadback? module).map (·.funcs.map (·.type)) == some (funcs.map (·.type))
#guard (canonicalReadback? module).map (·.funcs.map bodyBits) ==
  some [some ("i64", 0), some ("i64", 0x7FFFFFFFFFFFFFFF), some ("i64", 0x8000000000000000),
    some ("i64", 0xFFFFFFFFFFFFFFFF), some ("f32", 0xFF800001), some ("i32", 7)]
#guard (canonicalReadback? module).map (·.funcs.map bodyBits) !=
  some (funcs.reverse.map bodyBits)
#guard (canonicalReadback? module).map (·.globals.map (·.type)) == some (globals.map (·.type))

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.I64FunctionExample
