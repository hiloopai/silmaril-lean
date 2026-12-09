module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.TypeImport.Thms
public meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
public meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.TypeImport.Defs

/-! # Types followed by function imports: witness

Two distinct function types, then two function imports with nonempty names. The imports use
the types out of declaration order (`type 1`, then `type 0`). A kernel-checked theorem gives
the round trip; `#guard` pins the exact rendered text, the lexer's reproduction of the canonical
tree, and the imports read back with their names and type indices in order. -/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.TypeImportExample

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

def mixedDecls : List NumericDecl :=
  [([.num (.int .i32), .num (.int .i64)], [.num (.float .f32)]),
   ([.num (.float .f64)], [.num (.int .i32)])]

def mixedImports : List FuncImportDecl :=
  [("env", "log", ⟨⟨1, by decide⟩⟩), ("math", "mix", ⟨⟨0, by decide⟩⟩)]

def mixed : Wasm.Module := typeImportModule mixedDecls mixedImports

theorem mixed_numericTypeImports : NumericTypeImports mixed := by
  refine ⟨mixedDecls, mixedImports, ?_, ?_, rfl⟩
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
  · intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ⟨by decide, by decide, by decide⟩
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ⟨by decide, by decide, by decide⟩
    simp at hi

/-- Kernel-checked round trip through rendered WAT text. -/
theorem mixed_canonicalReadback : canonicalReadback? mixed = some mixed :=
  numericTypeImports_canonicalReadback mixed_numericTypeImports

/- Executable pins. -/
#guard (moduleSyntax? mixed).bind Binaryen.Toolkit.renderWatDocument? ==
  some ("(module (type (func (param i32 i64) (result f32))) " ++
    "(type (func (param f64) (result i32))) " ++
    "(import \"env\" \"log\" (func (type 1))) (import \"math\" \"mix\" (func (type 0))))")
#guard Formats.SExpEncoding.Wat.sexpWatFullExec? .core3
    ("(module (type (func (param i32 i64) (result f32))) " ++
      "(type (func (param f64) (result i32))) " ++
      "(import \"env\" \"log\" (func (type 1))) (import \"math\" \"mix\" (func (type 0))))") ==
    moduleSyntax? mixed
#guard (canonicalReadback? mixed).map (·.types) == some mixed.types
#guard (canonicalReadback? mixed).map (·.imports) ==
  some [⟨"env", "log", .func ⟨⟨1, by decide⟩⟩⟩, ⟨"math", "mix", .func ⟨⟨0, by decide⟩⟩⟩]
#guard (canonicalReadback? mixed).map (·.imports) != some mixed.imports.reverse
#guard ((canonicalReadback? mixed).bind moduleSyntax?).isSome &&
  (canonicalReadback? mixed).bind moduleSyntax? == moduleSyntax? mixed

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.TypeImportExample
