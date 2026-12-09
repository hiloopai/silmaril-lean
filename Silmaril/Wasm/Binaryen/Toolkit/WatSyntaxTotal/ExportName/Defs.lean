module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ExportModule.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ByteProfile.Defs

@[expose] public section

/-! # Modules ending in exports with arbitrary UTF-8 names

`TypeImportsMemoriesGlobalsFuncsUtf8Exports` is `ExportModule`'s
`TypeImportsMemoriesGlobalsFuncsExports` with one change: an export name needs only
`NameBytesOK` (its UTF-8 byte length is below the `u32` bound) instead of `NameOK` (printable
ASCII). Export names are `String`s, so they are valid UTF-8 by type; non-ASCII, control, `"` and
`\` characters are allowed.

Everything else is unchanged:
* import names still satisfy `NumericImportOK` (printable `NameOK`);
* the function conditions (`FuncOK`, `FuncInverse`) stay explicit;
* exports are function, memory or global exports (`ExportKindOK`);
* export indices are not checked against the module: this is a read-back condition, not Wasm
  validation.
-/

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm

/-- `TypeImportsMemoriesGlobalsFuncsExports` with `NameBytesOK` export names. -/
def TypeImportsMemoriesGlobalsFuncsUtf8Exports (m : Wasm.Module) : Prop :=
  ∃ ds ims ms gs fs es, (∀ d ∈ ds, NumericDeclOK d) ∧
    (∀ im ∈ ims, NumericImportOK ds.length im) ∧ (∀ mt ∈ ms, mt.address = .i32) ∧
    (∀ g ∈ gs, I32ConstGlobal g) ∧ (∀ e ∈ es, NameBytesOK e.name ∧ ExportKindOK e.index) ∧
    m = typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es ∧
    ∀ f ∈ fs, FuncOK m f ∧ FuncInverse (moduleContextAll m) f

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
