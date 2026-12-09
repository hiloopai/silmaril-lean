module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.MemoryGlobal.Thms
public meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
public meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.MemoryGlobal.Defs

/-! # Types, imports, memories and globals: witness

One function type; a `(mut i64)` global import and a function import; two `i32` memories, the
first with a maximum (`1 16`) and the second without (`256`); then two defined `i32` globals.
A kernel-checked theorem gives the round trip; `#guard` pins the exact rendered text, the
lexer's reproduction of the canonical tree, the present and absent maxima, and the order of every
field list read back. -/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.MemoryGlobalExample

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

def decls : List NumericDecl := [([.num (.int .i32)], [.num (.int .i64)])]

def imports : List Import :=
  [⟨"env", "counter", .global ⟨.var, .num (.int .i64)⟩⟩, ⟨"env", "log", .func ⟨⟨0, by decide⟩⟩⟩]

def memories : List MemoryType := [⟨.i32, ⟨1, some 16⟩⟩, ⟨.i32, ⟨256, none⟩⟩]

def globals : List Global :=
  [⟨⟨.var, .num (.int .i32)⟩, [.intConst .i32 42]⟩,
   ⟨⟨.const, .num (.int .i32)⟩, [.intConst .i32 7]⟩]

def mixed : Wasm.Module := typeImportsMemoriesGlobalsModule decls imports memories globals

theorem mixed_numericTypeImportsMemoriesGlobals : NumericTypeImportsMemoriesGlobals mixed := by
  refine ⟨decls, imports, memories, globals, ?_, ?_, ?_, ?_, rfl⟩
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
  · intro mt hmt
    rcases List.mem_cons.mp hmt with rfl | hmt
    · rfl
    rcases List.mem_cons.mp hmt with rfl | hmt
    · rfl
    simp at hmt
  · intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨rfl, _, rfl⟩
    rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨rfl, _, rfl⟩
    simp at hg

/-- Kernel-checked round trip through rendered WAT text. -/
theorem mixed_canonicalReadback : canonicalReadback? mixed = some mixed :=
  numericTypeImportsMemoriesGlobals_canonicalReadback mixed_numericTypeImportsMemoriesGlobals

/- Executable pins. -/
#guard (moduleSyntax? mixed).bind Binaryen.Toolkit.renderWatDocument? ==
  some ("(module (type (func (param i32) (result i64))) " ++
    "(import \"env\" \"counter\" (global (mut i64))) " ++
    "(import \"env\" \"log\" (func (type 0))) " ++
    "(memory 1 16) (memory 256) " ++
    "(global (mut i32) i32.const 42) (global i32 i32.const 7))")
#guard Formats.SExpEncoding.Wat.sexpWatFullExec? .core3
    ("(module (type (func (param i32) (result i64))) " ++
      "(import \"env\" \"counter\" (global (mut i64))) " ++
      "(import \"env\" \"log\" (func (type 0))) " ++
      "(memory 1 16) (memory 256) " ++
      "(global (mut i32) i32.const 42) (global i32 i32.const 7))") == moduleSyntax? mixed
#guard (canonicalReadback? mixed).map (·.types) == some mixed.types
#guard (canonicalReadback? mixed).map (·.imports) == some imports
#guard (canonicalReadback? mixed).map (·.memories) == some memories
#guard (canonicalReadback? mixed).map (·.memories) != some memories.reverse
#guard (canonicalReadback? mixed).map (·.memories.map (·.limits.max.map Fin.val)) ==
  some [some 16, none]
#guard (canonicalReadback? mixed).map (·.globals.map (·.type)) == some (globals.map (·.type))
#guard (canonicalReadback? mixed).bind (·.globals.mapM globalSyntax?) ==
  globals.mapM globalSyntax?
#guard ((canonicalReadback? mixed).bind moduleSyntax?).isSome &&
  (canonicalReadback? mixed).bind moduleSyntax? == moduleSyntax? mixed

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.MemoryGlobalExample
