module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ImportCompose.Thms
public meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
public meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ImportCompose.Thms

/-! # A whole module with non-ASCII import names: kernel-checked text round trip

`mixedModule` has:
* one function type `(i32) → ()`;
* a function import `"é\""` / `"λ\n"` of type 0;
* a global import `"Ω"` / `"ü"` of type `i32`;
* one `i32` memory, exported as `"ß"`.

None of these five names is `NameOK` (`names_not_nameOK`), so no printable-name subprofile
covers the module. `mixedModule_canonicalReadback` is a kernel-checked exact
`canonicalReadback?` from `exportsModule_canonicalReadback_bytes`. The `#guard` pins the rendered
text and is an executable check only.
-/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.ImportComposeExample

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

def decls : List NumericDecl := [([.num (.int .i32)], [])]

def imports : List Import :=
  [⟨"é\"", "λ\n", .func ⟨⟨0, by decide⟩⟩⟩, ⟨"Ω", "ü", .global ⟨.const, .num (.int .i32)⟩⟩]

def memories : List MemoryType := [⟨.i32, ⟨1, none⟩⟩]

def exports : List Export := [⟨"ß", .memory ⟨⟨0, by decide⟩⟩⟩]

def mixedModule : Wasm.Module :=
  typeImportsMemoriesGlobalsFuncsExportsModule decls imports memories [] [] exports

theorem names_not_nameOK :
    ¬ NameOK "é\"" ∧ ¬ NameOK "λ\n" ∧ ¬ NameOK "Ω" ∧ ¬ NameOK "ü" ∧ ¬ NameOK "ß" :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- **Kernel-checked exact text read-back** of a module with non-ASCII import and export names. -/
theorem mixedModule_canonicalReadback : canonicalReadback? mixedModule = some mixedModule := by
  refine exportsModule_canonicalReadback_bytes ?_ ?_ ?_ (by simp) ?_ (by simp)
  · intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · refine ⟨?_, ?_, by decide, by decide⟩
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact .i32
        simp at ht
      · intro t ht
        simp at ht
    simp at hd
  · intro im him
    rcases List.mem_cons.mp him with rfl | him
    · exact ⟨show U32Len "é\"".toUTF8.data.toList by decide,
        show U32Len "λ\n".toUTF8.data.toList by decide, show (0 : Nat) < 1 by decide⟩
    rcases List.mem_cons.mp him with rfl | him
    · exact ⟨show U32Len "Ω".toUTF8.data.toList by decide,
        show U32Len "ü".toUTF8.data.toList by decide, .i32⟩
    simp at him
  · intro mt hmt
    rcases List.mem_cons.mp hmt with rfl | hmt
    · rfl
    simp at hmt
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨show U32Len "ß".toUTF8.data.toList by decide, trivial⟩
    simp at he

#guard (moduleSyntax? mixedModule).bind Silmaril.Wasm.Binaryen.Toolkit.renderWatDocument? ==
  some ("(module (type (func (param i32) (result))) " ++
    "(import \"\\c3\\a9\\22\" \"\\ce\\bb\\0a\" (func (type 0))) " ++
    "(import \"\\ce\\a9\" \"\\c3\\bc\" (global i32)) (memory 1) " ++
    "(export \"\\c3\\9f\" (memory 0)))")

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.ImportComposeExample
