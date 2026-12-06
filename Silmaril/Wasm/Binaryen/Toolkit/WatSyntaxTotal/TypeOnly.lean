module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Thms

@[expose] public section

/-! # Singleton numeric type-only module profile -/

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

/-- A module containing one canonical singleton final function type and no other fields. -/
def typeOnlyModule (ps rs : List ValType) : Wasm.Module where
  types := [numericType ps rs]

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
