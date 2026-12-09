module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.GlobalField.Thms
public meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
public meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.GlobalField.Defs

/-! # Types, mixed imports and defined `i32` globals: witness

One function type; a mutable `i64` global import and a function import; then three defined
`i32` globals: mutable `42`, immutable `4294967295` (the largest 32-bit pattern) and mutable `0`.
A kernel-checked theorem gives the round trip; `#guard` pins the exact rendered text, the lexer's
reproduction of the canonical tree, and the globals read back in order. -/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.GlobalFieldExample

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

def decls : List NumericDecl := [([.num (.int .i32)], [.num (.int .i64)])]

def imports : List Import :=
  [⟨"env", "counter", .global ⟨.var, .num (.int .i64)⟩⟩, ⟨"env", "log", .func ⟨⟨0, by decide⟩⟩⟩]

def globals : List Global :=
  [⟨⟨.var, .num (.int .i32)⟩, [.intConst .i32 42]⟩,
   ⟨⟨.const, .num (.int .i32)⟩, [.intConst .i32 4294967295]⟩,
   ⟨⟨.var, .num (.int .i32)⟩, [.intConst .i32 0]⟩]

def mixed : Wasm.Module := typeImportsGlobalsModule decls imports globals

theorem mixed_numericTypeImportsGlobals : NumericTypeImportsGlobals mixed := by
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
    · exact ⟨by decide, by decide, .i64⟩
    rcases List.mem_cons.mp him with rfl | him
    · exact ⟨by decide, by decide, (by decide : 0 < 1)⟩
    simp at him
  · intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨rfl, _, rfl⟩
    rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨rfl, _, rfl⟩
    rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨rfl, _, rfl⟩
    simp at hg

/-- Kernel-checked round trip through rendered WAT text. -/
theorem mixed_canonicalReadback : canonicalReadback? mixed = some mixed :=
  numericTypeImportsGlobals_canonicalReadback mixed_numericTypeImportsGlobals

/- Executable pins. -/
#guard (moduleSyntax? mixed).bind Binaryen.Toolkit.renderWatDocument? ==
  some ("(module (type (func (param i32) (result i64))) " ++
    "(import \"env\" \"counter\" (global (mut i64))) " ++
    "(import \"env\" \"log\" (func (type 0))) " ++
    "(global (mut i32) i32.const 42) " ++
    "(global i32 i32.const 4294967295) " ++
    "(global (mut i32) i32.const 0))")
#guard Formats.SExpEncoding.Wat.sexpWatFullExec? .core3
    ("(module (type (func (param i32) (result i64))) " ++
      "(import \"env\" \"counter\" (global (mut i64))) " ++
      "(import \"env\" \"log\" (func (type 0))) " ++
      "(global (mut i32) i32.const 42) " ++
      "(global i32 i32.const 4294967295) " ++
      "(global (mut i32) i32.const 0))") == moduleSyntax? mixed
#guard (canonicalReadback? mixed).map (·.types) == some mixed.types
#guard (canonicalReadback? mixed).map (·.imports) == some imports
#guard (canonicalReadback? mixed).map (·.globals.map (·.type)) ==
  some (globals.map (·.type))
#guard (canonicalReadback? mixed).bind (·.globals.mapM globalSyntax?) ==
  globals.mapM globalSyntax?
#guard (canonicalReadback? mixed).bind (·.globals.mapM globalSyntax?) !=
  globals.reverse.mapM globalSyntax?
#guard ((canonicalReadback? mixed).bind moduleSyntax?).isSome &&
  (canonicalReadback? mixed).bind moduleSyntax? == moduleSyntax? mixed

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.GlobalFieldExample
