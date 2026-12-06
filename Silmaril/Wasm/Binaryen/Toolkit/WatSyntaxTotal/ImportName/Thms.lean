module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ImportName.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.TypeImportGlobal.Thms
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ImportName.Readback

/-! # Arbitrary UTF-8 import names: atom and import-tree inverses

* **Name capability** (`nameInverse_any`): every `String` has `NameInverse`. `nameSyntax?` emits
  a string atom for it, and `Unicode.utf8?` decodes the atom back.
* **Import trees** (`funcImport_inverse_of_names`, `globalImport_inverse_of_names`): an import is
  read back from the capability of both names plus its unchanged descriptor premise, a
  function-type lookup for function imports or `NumVal` for global imports. With
  `nameInverse_any` the name premises disappear (`funcImport_inverse_utf8`,
  `globalImport_inverse_utf8`).
* **Numeric imports of any module** (`numericImportKind_inverse`, `numericImports_inverse_append`):
  if the module's first `n` type indices are function types, `NumericImportKindOK n` alone gives
  the import inverse, and the import block of a `parseFields?` dispatch, for any names.
* **Byte-profile bridge**: `numericImportOK_bytes` gives `NumericImportOK → NumericImportBytesOK`,
  and `importBytesOK_of_numericBytes` gives the byte profile's `ImportBytesOK` from
  `NumericImportBytesOK`.

So in the byte-profile pipeline, the printable `NumericImportOK` on import names can be replaced by
`NumericImportBytesOK`. The parser side then needs only the kind (`numericImports_inverse_append`)
and the profile side only the byte bound (`importBytesOK_of_numericBytes`). No existing subprofile
predicate is changed here.
-/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm Silmaril.Wasm.Text

/-- Every name has the capability. -/
theorem nameInverse_any (s : String) : NameInverse s :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.nameInverse_any s

/-- A function import from the name capability and a function-type lookup. -/
theorem funcImport_inverse_of_names {I : Text.Core.IdCtx} {a b : String} {x : TypeIdx}
    (ha : NameInverse a) (hb : NameInverse b) (ht : ∃ ft, Wat.functionType? I x = some ft) :
    ImportInverse I ⟨a, b, .func x⟩ :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.funcImport_inverse_of_names ha hb ht

/-- A global import from the name capability and a numeric value type. -/
theorem globalImport_inverse_of_names {I : Text.Core.IdCtx} {a b : String} {g : GlobalType}
    (ha : NameInverse a) (hb : NameInverse b) (hg : NumVal g.value) :
    ImportInverse I ⟨a, b, .global g⟩ :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.globalImport_inverse_of_names ha hb hg

/-- **A function import with any names.** -/
theorem funcImport_inverse_utf8 {I : Text.Core.IdCtx} (a b : String) {x : TypeIdx}
    (ht : ∃ ft, Wat.functionType? I x = some ft) : ImportInverse I ⟨a, b, .func x⟩ :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.funcImport_inverse_utf8 a b ht

/-- **A global import with any names.** -/
theorem globalImport_inverse_utf8 {I : Text.Core.IdCtx} (a b : String) {g : GlobalType}
    (hg : NumVal g.value) : ImportInverse I ⟨a, b, .global g⟩ :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.globalImport_inverse_utf8 a b hg

/-- **A numeric import of any module from its kind alone**, for any names. -/
theorem numericImportKind_inverse {m : Wasm.Module} {n : Nat}
    (hft : ∀ x : TypeIdx, x.toNat < n → FuncTypeAt m x) {im : Import}
    (hk : NumericImportKindOK n im.type) : ImportInverse (moduleContextAll m) im :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.numericImportKind_inverse hft hk

/-- The import block of a `parseFields?` dispatch, from import kinds alone. -/
theorem numericImports_inverse_append {m : Wasm.Module} {n : Nat}
    (hft : ∀ x : TypeIdx, x.toNat < n → FuncTypeAt m x) {ims : List Import}
    (hk : ∀ im ∈ ims, NumericImportKindOK n im.type) {rest : List Text.SExp} {m₀ : Wasm.Module}
    (hm : Wat.parseFields? rest = some m₀) :
    ∃ ys, ims.mapM (importSyntax? (moduleContextAll m)) = some ys ∧
      Wat.parseFields? (ys ++ rest) = some { m₀ with imports := ims ++ m₀.imports } :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.numericImports_inverse_append hft hk hm

/-- Printable numeric imports are byte-bounded numeric imports. -/
theorem numericImportOK_bytes {n : Nat} {im : Import} (h : NumericImportOK n im) :
    NumericImportBytesOK n im :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.numericImportOK_bytes h

/-- The byte profile's import condition from byte-bounded numeric imports. -/
theorem importBytesOK_of_numericBytes {m : Wasm.Module} {n : Nat}
    (hft : ∀ x : TypeIdx, x.toNat < n → FuncTypeAt m x) {im : Import}
    (h : NumericImportBytesOK n im) : ImportBytesOK m im :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.importBytesOK_of_numericBytes hft h

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
