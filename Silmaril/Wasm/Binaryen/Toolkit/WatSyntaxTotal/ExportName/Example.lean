module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ExportName.Thms
public meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
public meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ExportName.Defs

/-! # Exports with UTF-8 names: witness

`utf8Module` has one `i32` memory, one `(mut i32)` global, and two exports: the memory under
`"é\n\"\\"` (a non-ASCII character, a control character, a quote and a backslash) and the
global under `"Ω"`. Neither name is `NameOK` (`names_not_nameOK`), so `ExportModule` does not
cover the module. `utf8Module_canonicalReadback` is a kernel-checked exact text read-back from
`typeImportsMemoriesGlobalsFuncsUtf8Exports_canonicalReadback`. The `#guard` pins the rendered
text and is an executable check only.
-/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.ExportNameExample

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

def memName : String := "é\n\"\\"

def globalName : String := "Ω"

def exports : List Export :=
  [⟨memName, .memory ⟨⟨0, by decide⟩⟩⟩, ⟨globalName, .global ⟨⟨0, by decide⟩⟩⟩]

def utf8Module : Wasm.Module :=
  typeImportsMemoriesGlobalsFuncsExportsModule [] [] [⟨.i32, ⟨1, none⟩⟩]
    [⟨⟨.var, .num (.int .i32)⟩, [.intConst .i32 42]⟩] [] exports

theorem names_not_nameOK : ¬ NameOK memName ∧ ¬ NameOK globalName := ⟨by decide, by decide⟩

theorem utf8Module_subprofile : TypeImportsMemoriesGlobalsFuncsUtf8Exports utf8Module := by
  refine ⟨[], [], [⟨.i32, ⟨1, none⟩⟩], [⟨⟨.var, .num (.int .i32)⟩, [.intConst .i32 42]⟩], [],
    exports, by simp, by simp, ?_, ?_, ?_, rfl, by simp⟩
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
    · exact ⟨show U32Len memName.toUTF8.data.toList by decide, trivial⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨show U32Len globalName.toUTF8.data.toList by decide, trivial⟩
    simp at he

/-- **Kernel-checked exact text read-back** of a module with non-ASCII export names. -/
theorem utf8Module_canonicalReadback : canonicalReadback? utf8Module = some utf8Module :=
  typeImportsMemoriesGlobalsFuncsUtf8Exports_canonicalReadback utf8Module_subprofile

#guard (moduleSyntax? utf8Module).bind Silmaril.Wasm.Binaryen.Toolkit.renderWatDocument? ==
  some ("(module (memory 1) (global (mut i32) i32.const 42) " ++
    "(export \"\\c3\\a9\\0a\\22\\5c\" (memory 0)) (export \"\\ce\\a9\" (global 0)))")

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.ExportNameExample
