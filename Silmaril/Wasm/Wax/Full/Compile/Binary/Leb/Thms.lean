module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.Leb.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Leb

public section

/-! # LEB128 writers: properties -/

namespace Silmaril.Wasm.Wax.Full.Binary

/-- The unsigned writer is read back exactly. -/
theorem ulebValue_uleb (n : Nat) : ulebValue (uleb n) = n :=
  Proofs.Wasm.Wax.Full.Compile.Binary.ulebValue_uleb n

/-- The signed writer is read back exactly. -/
theorem slebValue_sleb (i : Int) : slebValue (sleb i) = i :=
  Proofs.Wasm.Wax.Full.Compile.Binary.slebValue_sleb i

/-- A nonnegative value written with the signed writer reads back unsigned: upstream's
habit of writing some indices with `sint` produces valid (if not always minimal) `u32`s. -/
theorem ulebValue_sleb {i : Int} (h : 0 ≤ i) : (ulebValue (sleb i) : Int) = i :=
  Proofs.Wasm.Wax.Full.Compile.Binary.ulebValue_sleb i h

end Silmaril.Wasm.Wax.Full.Binary
