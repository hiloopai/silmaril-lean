module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.NumGlobal.Thms
public meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
public meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.NumGlobal.Defs

/-! # Types, mixed imports and defined numeric globals: witness

One function type; a mutable `f32` global import and a function import; then eight defined
globals, each numeric type in both mutabilities:

* `i32`: `0x80000000` (immutable) and `0xFFFFFFFF` (mutable);
* `i64`: `0xFFFFFFFFFFFFFFFF` (mutable) and `0x8000000000000000` (immutable);
* `f32`: negative zero `0x80000000` (immutable) and the quiet NaN payload `0x7FC00001` (mutable);
* `f64`: the negative signalling NaN `0xFFF0000000000001` (mutable) and `1.0` (immutable).

A kernel-checked theorem gives the round trip with exact `Core` equality (every bit pattern
included); `#guard` pins the exact rendered text, the lexer's reproduction of the canonical tree,
and the global types and initializer bits read back in order. -/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.NumGlobalExample

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

def decls : List NumericDecl := [([.num (.int .i32)], [.num (.int .i64)])]

def imports : List Import :=
  [⟨"env", "scale", .global ⟨.var, .num (.float .f32)⟩⟩, ⟨"env", "log", .func ⟨⟨0, by decide⟩⟩⟩]

def globals : List Global :=
  [⟨⟨.const, .num (.int .i32)⟩, [.intConst .i32 0x80000000]⟩,
   ⟨⟨.var, .num (.int .i32)⟩, [.intConst .i32 0xFFFFFFFF]⟩,
   ⟨⟨.var, .num (.int .i64)⟩, [.intConst .i64 0xFFFFFFFFFFFFFFFF]⟩,
   ⟨⟨.const, .num (.int .i64)⟩, [.intConst .i64 0x8000000000000000]⟩,
   ⟨⟨.const, .num (.float .f32)⟩, [.floatConst .f32 0x80000000]⟩,
   ⟨⟨.var, .num (.float .f32)⟩, [.floatConst .f32 0x7FC00001]⟩,
   ⟨⟨.var, .num (.float .f64)⟩, [.floatConst .f64 0xFFF0000000000001]⟩,
   ⟨⟨.const, .num (.float .f64)⟩, [.floatConst .f64 0x3FF0000000000000]⟩]

def mixed : Wasm.Module := typeImportsGlobalsModule decls imports globals

theorem mixed_numericTypeImportsNumGlobals : NumericTypeImportsNumGlobals mixed := by
  refine ⟨decls, imports, globals, ?_, ?_, ?_, rfl⟩
  · intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · refine ⟨?_, ?_, by decide, by decide⟩
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact .i32
        simp at ht
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact .i64
        simp at ht
    simp at hd
  · intro im him
    rcases List.mem_cons.mp him with rfl | him
    · exact ⟨by decide, by decide, .f32⟩
    rcases List.mem_cons.mp him with rfl | him
    · exact ⟨by decide, by decide, (by decide : 0 < 1)⟩
    simp at him
  · intro g hg
    simp only [globals, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl ⟨rfl, _, rfl⟩
    · exact .inl ⟨rfl, _, rfl⟩
    · exact .inr (.inl ⟨rfl, _, rfl⟩)
    · exact .inr (.inl ⟨rfl, _, rfl⟩)
    · exact .inr (.inr (.inl ⟨rfl, _, rfl⟩))
    · exact .inr (.inr (.inl ⟨rfl, _, rfl⟩))
    · exact .inr (.inr (.inr ⟨rfl, _, rfl⟩))
    · exact .inr (.inr (.inr ⟨rfl, _, rfl⟩))

/-- Kernel-checked round trip through rendered WAT text. -/
theorem mixed_canonicalReadback : canonicalReadback? mixed = some mixed :=
  numericTypeImportsNumGlobals_canonicalReadback mixed_numericTypeImportsNumGlobals

/-- The initializer's type tag and raw bits, for the pins below (`Instr` has no `BEq`). -/
def constBits : Global → Option (String × Nat)
  | ⟨_, [.intConst .i32 b]⟩ => some ("i32", b.toNat)
  | ⟨_, [.intConst .i64 b]⟩ => some ("i64", b.toNat)
  | ⟨_, [.floatConst .f32 b]⟩ => some ("f32", b.toNat)
  | ⟨_, [.floatConst .f64 b]⟩ => some ("f64", b.toNat)
  | _ => none

/- Executable pins. -/
#guard (moduleSyntax? mixed).bind Binaryen.Toolkit.renderWatDocument? ==
  some ("(module (type (func (param i32) (result i64))) " ++
    "(import \"env\" \"scale\" (global (mut f32))) " ++
    "(import \"env\" \"log\" (func (type 0))) " ++
    "(global i32 i32.const 2147483648) " ++
    "(global (mut i32) i32.const 4294967295) " ++
    "(global (mut i64) i64.const 18446744073709551615) " ++
    "(global i64 i64.const 9223372036854775808) " ++
    "(global f32 f32.const -0x0p+0) " ++
    "(global (mut f32) f32.const nan:0x400001) " ++
    "(global (mut f64) f64.const -nan:0x1) " ++
    "(global f64 f64.const 0x1p+0))")
#guard Formats.SExpEncoding.Wat.sexpWatFullExec? .core3
    ("(module (type (func (param i32) (result i64))) " ++
      "(import \"env\" \"scale\" (global (mut f32))) " ++
      "(import \"env\" \"log\" (func (type 0))) " ++
      "(global i32 i32.const 2147483648) " ++
      "(global (mut i32) i32.const 4294967295) " ++
      "(global (mut i64) i64.const 18446744073709551615) " ++
      "(global i64 i64.const 9223372036854775808) " ++
      "(global f32 f32.const -0x0p+0) " ++
      "(global (mut f32) f32.const nan:0x400001) " ++
      "(global (mut f64) f64.const -nan:0x1) " ++
      "(global f64 f64.const 0x1p+0))") == moduleSyntax? mixed
#guard (canonicalReadback? mixed).map (·.types) == some mixed.types
#guard (canonicalReadback? mixed).map (·.imports) == some imports
#guard (canonicalReadback? mixed).map (·.globals.map (·.type)) ==
  some (globals.map (·.type))
#guard (canonicalReadback? mixed).map (·.globals.map constBits) ==
  some [some ("i32", 0x80000000), some ("i32", 0xFFFFFFFF),
    some ("i64", 0xFFFFFFFFFFFFFFFF), some ("i64", 0x8000000000000000),
    some ("f32", 0x80000000), some ("f32", 0x7FC00001),
    some ("f64", 0xFFF0000000000001), some ("f64", 0x3FF0000000000000)]
#guard (canonicalReadback? mixed).map (·.globals.map constBits) !=
  some (globals.reverse.map constBits)
#guard ((canonicalReadback? mixed).bind moduleSyntax?).isSome &&
  (canonicalReadback? mixed).bind moduleSyntax? == moduleSyntax? mixed

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.NumGlobalExample
