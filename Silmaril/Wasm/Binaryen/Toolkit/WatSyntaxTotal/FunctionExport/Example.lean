module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.FunctionExport.Thms
public meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
public meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.FunctionExport.Defs

/-! # Exported defined functions: witness

Two types (`(param i32) (result i64)` and `(result i32)`); a `(mut i64)` global import and a
function import; a memory; a defined global; two defined functions of `type 1` returning
`i32.const 7` and `i32.const 4294967295`; and exports of both defined functions (`func 1` and
`func 2`, nonzero because the imported function is `func 0`) and the memory. The imported-function
export is the separate case of #8416's `ExportModule` witness. A kernel-checked theorem gives the
round trip through the production document text bridge, with `FuncInverse` discharged by #8418's
`function_parser_inverse` and `FuncOK` derived independently; `#guard` pins the exact text, the
lexer's reproduction of the canonical tree, and field order. -/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.FunctionExportExample

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

def decls : List NumericDecl :=
  [([.num (.int .i32)], [.num (.int .i64)]), ([], [.num (.int .i32)])]

def imports : List Import :=
  [⟨"env", "counter", .global ⟨.var, .num (.int .i64)⟩⟩, ⟨"env", "log", .func ⟨⟨0, by decide⟩⟩⟩]

def memories : List MemoryType := [⟨.i32, ⟨1, some 16⟩⟩]

def globals : List Global := [⟨⟨.var, .num (.int .i32)⟩, [.intConst .i32 42]⟩]

def funcs : List Func :=
  [i32ConstFunction ⟨⟨1, by decide⟩⟩ 7, i32ConstFunction ⟨⟨1, by decide⟩⟩ 4294967295]

def exports : List Export :=
  [⟨"answer", .func ⟨⟨1, by decide⟩⟩⟩, ⟨"max", .func ⟨⟨2, by decide⟩⟩⟩,
   ⟨"memory", .memory ⟨⟨0, by decide⟩⟩⟩]

def exported : Wasm.Module :=
  typeImportsMemoriesGlobalsFuncsExportsModule decls imports memories globals funcs exports

theorem exported_member : I32ConstFunctionsExports exported := by
  refine ⟨decls, imports, memories, globals, funcs, exports, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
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
    rcases List.mem_cons.mp hd with rfl | hd
    · refine ⟨by simp, ?_, by decide, by decide⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact .i32
      simp at ht
    simp at hd
  · intro im him
    rcases List.mem_cons.mp him with rfl | him
    · exact ⟨by decide, by decide, .i64⟩
    rcases List.mem_cons.mp him with rfl | him
    · exact ⟨by decide, by decide, (by decide : 0 < 2)⟩
    simp at him
  · intro mt hmt
    rcases List.mem_cons.mp hmt with rfl | hmt
    · rfl
    simp at hmt
  · intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨rfl, _, rfl⟩
    simp at hg
  · intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact ⟨_, _, _, rfl, rfl⟩
    rcases List.mem_cons.mp hf with rfl | hf
    · exact ⟨_, _, _, rfl, rfl⟩
    simp at hf
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨by decide, trivial⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨by decide, trivial⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨by decide, trivial⟩
    simp at he

/-- Kernel-checked round trip through rendered WAT text, with no function premise. -/
theorem exported_canonicalReadback : canonicalReadback? exported = some exported :=
  i32ConstFunctionsExports_canonicalReadback exported_member

/- Executable pins. -/
#guard (moduleSyntax? exported).bind Binaryen.Toolkit.renderWatDocument? ==
  some ("(module (type (func (param i32) (result i64))) " ++
    "(type (func (param) (result i32))) " ++
    "(import \"env\" \"counter\" (global (mut i64))) " ++
    "(import \"env\" \"log\" (func (type 0))) " ++
    "(memory 1 16) (global (mut i32) i32.const 42) " ++
    "(func (type 1) (local) i32.const 7) " ++
    "(func (type 1) (local) i32.const 4294967295) " ++
    "(export \"answer\" (func 1)) (export \"max\" (func 2)) (export \"memory\" (memory 0)))")
#guard Formats.SExpEncoding.Wat.sexpWatFullExec? .core3
    ("(module (type (func (param i32) (result i64))) " ++
      "(type (func (param) (result i32))) " ++
      "(import \"env\" \"counter\" (global (mut i64))) " ++
      "(import \"env\" \"log\" (func (type 0))) " ++
      "(memory 1 16) (global (mut i32) i32.const 42) " ++
      "(func (type 1) (local) i32.const 7) " ++
      "(func (type 1) (local) i32.const 4294967295) " ++
      "(export \"answer\" (func 1)) (export \"max\" (func 2)) (export \"memory\" (memory 0)))") ==
    moduleSyntax? exported
#guard (canonicalReadback? exported).map (·.exports) == some exports
#guard (canonicalReadback? exported).map (·.funcs.map (·.type)) == some (funcs.map (·.type))
#guard (canonicalReadback? exported).map (·.funcs.length) == some 2
#guard (canonicalReadback? exported).map (·.imports) == some imports
#guard ((canonicalReadback? exported).bind moduleSyntax?).isSome &&
  (canonicalReadback? exported).bind moduleSyntax? == moduleSyntax? exported
#guard (canonicalReadback? exported).bind moduleSyntax? !=
  moduleSyntax? (typeImportsMemoriesGlobalsFuncsExportsModule decls imports memories globals
    funcs.reverse exports)

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.FunctionExportExample
