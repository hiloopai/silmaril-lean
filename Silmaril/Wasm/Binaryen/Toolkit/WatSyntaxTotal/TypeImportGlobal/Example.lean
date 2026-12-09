module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.TypeImportGlobal.Thms
public meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
public meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.TypeImportGlobal.Defs

/-! # Types followed by interleaved function and global imports: witness

Two function types, then four imports in mixed order: a mutable `i64` global, a function using
`type 1`, an immutable `f64` global, and a function using `type 0`. A kernel-checked theorem
gives the round trip; `#guard` pins the exact rendered text, the lexer's reproduction of the
canonical tree, and the imports read back in their original order. -/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.TypeImportGlobalExample

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

def decls : List NumericDecl :=
  [([.num (.int .i32), .num (.int .i64)], [.num (.float .f32)]),
   ([.num (.float .f64)], [.num (.int .i32)])]

def imports : List Import :=
  [⟨"env", "counter", .global ⟨.var, .num (.int .i64)⟩⟩,
   ⟨"env", "log", .func ⟨⟨1, by decide⟩⟩⟩,
   ⟨"math", "pi", .global ⟨.const, .num (.float .f64)⟩⟩,
   ⟨"math", "mix", .func ⟨⟨0, by decide⟩⟩⟩]

def mixed : Wasm.Module := typeImportsModule decls imports

theorem mixed_numericTypeMixedImports : NumericTypeMixedImports mixed := by
  refine ⟨decls, imports, ?_, ?_, rfl⟩
  · intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · refine ⟨?_, ?_, by decide, by decide⟩
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact .i32
        rcases List.mem_cons.mp ht with rfl | ht
        · exact .i64
        simp at ht
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact .f32
        simp at ht
    rcases List.mem_cons.mp hd with rfl | hd
    · refine ⟨?_, ?_, by decide, by decide⟩
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact .f64
        simp at ht
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact .i32
        simp at ht
    simp at hd
  · intro im him
    rcases List.mem_cons.mp him with rfl | him
    · exact ⟨by decide, by decide, .i64⟩
    rcases List.mem_cons.mp him with rfl | him
    · exact ⟨by decide, by decide, (by decide : 1 < 2)⟩
    rcases List.mem_cons.mp him with rfl | him
    · exact ⟨by decide, by decide, .f64⟩
    rcases List.mem_cons.mp him with rfl | him
    · exact ⟨by decide, by decide, (by decide : 0 < 2)⟩
    simp at him

/-- Kernel-checked round trip through rendered WAT text. -/
theorem mixed_canonicalReadback : canonicalReadback? mixed = some mixed :=
  numericTypeMixedImports_canonicalReadback mixed_numericTypeMixedImports

/- Executable pins. -/
#guard (moduleSyntax? mixed).bind Binaryen.Toolkit.renderWatDocument? ==
  some ("(module (type (func (param i32 i64) (result f32))) " ++
    "(type (func (param f64) (result i32))) " ++
    "(import \"env\" \"counter\" (global (mut i64))) " ++
    "(import \"env\" \"log\" (func (type 1))) " ++
    "(import \"math\" \"pi\" (global f64)) " ++
    "(import \"math\" \"mix\" (func (type 0))))")
#guard Formats.SExpEncoding.Wat.sexpWatFullExec? .core3
    ("(module (type (func (param i32 i64) (result f32))) " ++
      "(type (func (param f64) (result i32))) " ++
      "(import \"env\" \"counter\" (global (mut i64))) " ++
      "(import \"env\" \"log\" (func (type 1))) " ++
      "(import \"math\" \"pi\" (global f64)) " ++
      "(import \"math\" \"mix\" (func (type 0))))") == moduleSyntax? mixed
#guard (canonicalReadback? mixed).map (·.types) == some mixed.types
#guard (canonicalReadback? mixed).map (·.imports) == some imports
#guard (canonicalReadback? mixed).map (·.imports) != some imports.reverse
#guard ((canonicalReadback? mixed).bind moduleSyntax?).isSome &&
  (canonicalReadback? mixed).bind moduleSyntax? == moduleSyntax? mixed

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.TypeImportGlobalExample
