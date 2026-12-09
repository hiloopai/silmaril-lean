module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ExportModule.Thms
public meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
public meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ExportModule.Defs

/-! # Modules ending in exports: function-free witness

One type, a `(mut i64)` global import and a function import, a memory, a defined global, and
three exports: the memory, the defined global (`global 1`, after the imported global), and the
imported function (`func 0`). There are no defined functions, so no `FuncInverse` premise is
used. A kernel-checked theorem gives the round trip through the production document text
bridge; `#guard` pins the exact rendered text, the lexer's reproduction of the canonical tree,
and the exports read back in order. An instance with an exported *defined* function waits for
the single-field function inverse. -/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.ExportModuleExample

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

def decls : List NumericDecl := [([.num (.int .i32)], [.num (.int .i64)])]

def imports : List Import :=
  [⟨"env", "counter", .global ⟨.var, .num (.int .i64)⟩⟩, ⟨"env", "log", .func ⟨⟨0, by decide⟩⟩⟩]

def memories : List MemoryType := [⟨.i32, ⟨1, some 16⟩⟩]

def globals : List Global := [⟨⟨.var, .num (.int .i32)⟩, [.intConst .i32 42]⟩]

def exports : List Export :=
  [⟨"memory", .memory ⟨⟨0, by decide⟩⟩⟩, ⟨"total", .global ⟨⟨1, by decide⟩⟩⟩,
   ⟨"log", .func ⟨⟨0, by decide⟩⟩⟩]

def exported : Wasm.Module :=
  typeImportsMemoriesGlobalsFuncsExportsModule decls imports memories globals [] exports

theorem exported_member : TypeImportsMemoriesGlobalsFuncsExports exported := by
  refine ⟨decls, imports, memories, globals, [], exports, ?_, ?_, ?_, ?_, ?_, rfl, by simp⟩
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
    simp at hmt
  · intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨rfl, _, rfl⟩
    simp at hg
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨by decide, trivial⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨by decide, trivial⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨by decide, trivial⟩
    simp at he

/-- Kernel-checked round trip through rendered WAT text. -/
theorem exported_canonicalReadback : canonicalReadback? exported = some exported :=
  typeImportsMemoriesGlobalsFuncsExports_canonicalReadback exported_member

/- Executable pins. -/
#guard (moduleSyntax? exported).bind Binaryen.Toolkit.renderWatDocument? ==
  some ("(module (type (func (param i32) (result i64))) " ++
    "(import \"env\" \"counter\" (global (mut i64))) " ++
    "(import \"env\" \"log\" (func (type 0))) " ++
    "(memory 1 16) (global (mut i32) i32.const 42) " ++
    "(export \"memory\" (memory 0)) (export \"total\" (global 1)) " ++
    "(export \"log\" (func 0)))")
#guard Formats.SExpEncoding.Wat.sexpWatFullExec? .core3
    ("(module (type (func (param i32) (result i64))) " ++
      "(import \"env\" \"counter\" (global (mut i64))) " ++
      "(import \"env\" \"log\" (func (type 0))) " ++
      "(memory 1 16) (global (mut i32) i32.const 42) " ++
      "(export \"memory\" (memory 0)) (export \"total\" (global 1)) " ++
      "(export \"log\" (func 0)))") == moduleSyntax? exported
#guard (canonicalReadback? exported).map (·.exports) == some exports
#guard (canonicalReadback? exported).map (·.exports) != some exports.reverse
#guard (canonicalReadback? exported).map (·.imports) == some imports
#guard (canonicalReadback? exported).map (·.memories) == some memories
#guard ((canonicalReadback? exported).bind moduleSyntax?).isSome &&
  (canonicalReadback? exported).bind moduleSyntax? == moduleSyntax? exported

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.ExportModuleExample
