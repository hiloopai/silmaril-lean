module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.NumGlobalExport.Thms
public meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
public meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.NumGlobalExport.Defs

/-! # Numeric globals, a constant function and an export: witness

The module Wax's `compileWat` output reads as (`Wax.Full.CoreWat.Global`): one type `() → i32`,
eight globals with the bit patterns of #8592's example (each of `i32`, `i64`, `f32`, `f64` in
both mutabilities, with boundary and NaN bit patterns), the function `i32.const 7` and the export `"run"`. A kernel-checked
theorem gives the round trip through canonical Core WAT with exact `Core` equality; `#guard` pins
the rendered text and the globals' types and initializer bits in order. -/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.NumGlobalExportExample

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

def decls : List NumericDecl := [([], [.num (.int .i32)])]

def globals : List Global :=
  [⟨⟨.const, .num (.int .i32)⟩, [.intConst .i32 0x80000000]⟩,
   ⟨⟨.var, .num (.int .i32)⟩, [.intConst .i32 0xFFFFFFFF]⟩,
   ⟨⟨.var, .num (.int .i64)⟩, [.intConst .i64 0xFFFFFFFFFFFFFFFF]⟩,
   ⟨⟨.const, .num (.int .i64)⟩, [.intConst .i64 0x8000000000000000]⟩,
   ⟨⟨.const, .num (.float .f32)⟩, [.floatConst .f32 0x80000000]⟩,
   ⟨⟨.var, .num (.float .f32)⟩, [.floatConst .f32 0x7FC00001]⟩,
   ⟨⟨.var, .num (.float .f64)⟩, [.floatConst .f64 0xFFF0000000000001]⟩,
   ⟨⟨.const, .num (.float .f64)⟩, [.floatConst .f64 0x3FF0000000000000]⟩]

def funcs : List Func := [i32ConstFunction ⟨⟨0, by decide⟩⟩ 7]

def exports : List Export := [⟨"run", .func ⟨⟨0, by decide⟩⟩⟩]

def module : Wasm.Module :=
  typeImportsMemoriesGlobalsFuncsExportsModule decls [] [] globals funcs exports

theorem module_member : NumConstFunctionsExports module := by
  refine ⟨decls, [], [], globals, funcs, exports, ?_, by simp, by simp,
    fun g hg => ?_, ?_, ?_, rfl⟩
  · intro d hd
    simp only [decls, List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd
    exact ⟨by simp, fun t ht => by simp at ht; subst ht; exact .i32, by decide, by decide⟩
  · simp only [globals, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl ⟨rfl, _, rfl⟩
    · exact .inl ⟨rfl, _, rfl⟩
    · exact .inr (.inl ⟨rfl, _, rfl⟩)
    · exact .inr (.inl ⟨rfl, _, rfl⟩)
    · exact .inr (.inr (.inl ⟨rfl, _, rfl⟩))
    · exact .inr (.inr (.inl ⟨rfl, _, rfl⟩))
    · exact .inr (.inr (.inr ⟨rfl, _, rfl⟩))
    · exact .inr (.inr (.inr ⟨rfl, _, rfl⟩))
  · intro f hf
    simp only [funcs, List.mem_cons, List.not_mem_nil, or_false] at hf
    subst hf
    exact .inl ⟨_, _, _, rfl, rfl⟩
  · intro e he
    simp only [exports, List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    exact ⟨by decide, trivial⟩

/-- Kernel-checked round trip through rendered WAT text. -/
theorem module_canonicalReadback : canonicalReadback? module = some module :=
  numConstFunctionsExports_canonicalReadback module_member

/-- The initializer's type tag and raw bits, for the pins below (`Instr` has no `BEq`). -/
def constBits : Global → Option (String × Nat)
  | ⟨_, [.intConst .i32 b]⟩ => some ("i32", b.toNat)
  | ⟨_, [.intConst .i64 b]⟩ => some ("i64", b.toNat)
  | ⟨_, [.floatConst .f32 b]⟩ => some ("f32", b.toNat)
  | ⟨_, [.floatConst .f64 b]⟩ => some ("f64", b.toNat)
  | _ => none

/- Executable pins. -/
#guard (moduleSyntax? module).bind Binaryen.Toolkit.renderWatDocument? ==
  some ("(module (type (func (param) (result i32))) " ++
    "(global i32 i32.const 2147483648) " ++
    "(global (mut i32) i32.const 4294967295) " ++
    "(global (mut i64) i64.const 18446744073709551615) " ++
    "(global i64 i64.const 9223372036854775808) " ++
    "(global f32 f32.const -0x0p+0) " ++
    "(global (mut f32) f32.const nan:0x400001) " ++
    "(global (mut f64) f64.const -nan:0x1) " ++
    "(global f64 f64.const 0x1p+0) " ++
    "(func (type 0) (local) i32.const 7) " ++
    "(export \"run\" (func 0)))")
#guard (canonicalReadback? module).map (·.types) == some module.types
#guard (canonicalReadback? module).map (·.exports) == some exports
#guard (canonicalReadback? module).map (·.globals.map (·.type)) ==
  some (globals.map (·.type))
#guard (canonicalReadback? module).map (·.globals.map constBits) ==
  some [some ("i32", 0x80000000), some ("i32", 0xFFFFFFFF),
    some ("i64", 0xFFFFFFFFFFFFFFFF), some ("i64", 0x8000000000000000),
    some ("f32", 0x80000000), some ("f32", 0x7FC00001),
    some ("f64", 0xFFF0000000000001), some ("f64", 0x3FF0000000000000)]
#guard (canonicalReadback? module).map (·.globals.map constBits) !=
  some (globals.reverse.map constBits)
#guard (canonicalReadback? module).bind (·.funcs.mapM (functionSyntax? (moduleContextAll module)))
    == funcs.mapM (functionSyntax? (moduleContextAll module))

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.NumGlobalExportExample
