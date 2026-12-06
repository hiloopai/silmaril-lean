module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.TypeImportGlobal.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ByteProfile.Defs

@[expose] public section

/-! # Import names: a name capability and byte-bounded numeric imports

* `NameInverse s`: the capability an import or export proof needs from a name. `nameSyntax?`
  emits a string atom for `s`, and `Unicode.utf8?` decodes that atom's bytes back to `s`. It
  holds for **every** `String`. It is stated separately so that import and export inverses can
  take it as a premise and compose, instead of each assuming `NameOK`.
* `NumericImportBytesOK n im`: `NumericImportOK n im` with each name's printable `NameOK`
  replaced by `NameBytesOK` (UTF-8 byte length below the `u32` bound). The import kind condition
  `NumericImportKindOK` is unchanged: a function import names a type index below `n`, and a global
  import has a numeric value type.

Names are `String`s, so valid UTF-8 by type. None of this is Wasm validation.
-/

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm

/-- The name capability: a string atom that decodes back to the name. -/
def NameInverse (s : String) : Prop :=
  ∃ bs, nameSyntax? s = some (.atom (.str bs)) ∧ Unicode.utf8? bs = some s

/-- `NumericImportOK` with `NameBytesOK` names; the kind condition is unchanged. -/
def NumericImportBytesOK (n : Nat) (im : Import) : Prop :=
  NameBytesOK im.moduleName ∧ NameBytesOK im.name ∧ NumericImportKindOK n im.type

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
