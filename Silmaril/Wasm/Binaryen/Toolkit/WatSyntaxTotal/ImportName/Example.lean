module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ImportName.Thms

/-! # Import names: witnesses

* `globalImport`: `(import "é\"" "λ\n" (global i32))`. Neither name is `NameOK`
  (`names_not_nameOK`). `globalImport_inverse` is its kernel-checked import-tree inverse, in any
  identifier context.
* `funcImport`: the same names on a function import of type 0. `funcImport_inverse` is its
  import-tree inverse in the context of a module whose type 0 is a function type, from
  `numericImportKind_inverse`.

These are import-tree statements. No module-level read-back is claimed here.
-/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.ImportNameExample

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

def moduleName : String := "é\""

def fieldName : String := "λ\n"

theorem names_not_nameOK : ¬ NameOK moduleName ∧ ¬ NameOK fieldName := ⟨by decide, by decide⟩

def globalImport : Import := ⟨moduleName, fieldName, .global ⟨.const, .num (.int .i32)⟩⟩

theorem globalImport_inverse (I : Text.Core.IdCtx) : ImportInverse I globalImport :=
  globalImport_inverse_utf8 moduleName fieldName .i32

def funcImport : Import := ⟨moduleName, fieldName, .func ⟨⟨0, by decide⟩⟩⟩

def typeModule : Wasm.Module := typeImportsModule [([.num (.int .i32)], [])] []

theorem funcImport_inverse : ImportInverse (moduleContextAll typeModule) funcImport :=
  numericImportKind_inverse (n := 1) (fun x hx => by
    refine ⟨true, [], { params := [.num (.int .i32)], results := [] }, ?_⟩
    have : x.toNat = 0 := by omega
    simp [typeModule, typeImportsModule, numericTypesModule, Wasm.Module.typeDefinitions, this]
    rfl) (show (0 : Nat) < 1 by decide)

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.ImportNameExample
