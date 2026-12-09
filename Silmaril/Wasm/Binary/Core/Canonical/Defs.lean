module

public import Silmaril.Wasm.Binary.Core.Decode
public import Silmaril.Wasm.Binaryen.Exe.Encode

@[expose] public section

/-! # Canonical binaries

`canonical? b` decodes `b` with the executable decoder and re-encodes the module with the
certified encoder `Binaryen.Exe.encodeModule?`: minimal LEB128, no custom sections, empty
sections omitted, single-member recursion groups and final sub types without supertypes written
bare, default table initializers implicit, function-index element segments compacted, and a data
count section exactly when there are data segments. It fails when either side fails.

The laws are in `Canonical/Thms.lean`; the read-back that makes them non-trivial is
`Binary.Core.decode?_complete` (`Readback/Thms.lean`).
-/

namespace Silmaril.Wasm.Binary.Core

/-- Decode, then re-encode canonically. -/
def canonical? (b : ByteArray) : Option (List UInt8) :=
  (decode? b).bind fun m => (Binaryen.Exe.encodeModule? m).toOption

end Silmaril.Wasm.Binary.Core
