module

public import Silmaril.Wasm.Wax.Full.Decompile.Names.Alloc.Defs
public import Silmaril.Wasm.Wax.Full.Identifier.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Names.WaxPolicy

public section

/-! # The Wax identifier policy

Validity is `Full.Identifier.isValid`, upstream's `Identifier.is_valid`: Unicode
`XID_Start`/`XID_Continue` scalars, the ASCII identifier characters, and a leading `_` only
when more characters follow. With it, every guarantee in `Names.Alloc.Thms` holds for Wax
identifiers. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Names

/-- `_n` suffixes keep a Wax identifier one. -/
theorem waxIsValid_suffix (s : String) (n : Nat) (h : Identifier.isValid s = true) :
    Identifier.isValid (s ++ "_" ++ toString n) = true :=
  Proofs.Wasm.Wax.Full.Decompile.Names.WaxPolicy.isValid_suffix s n h

/-- The Wax identifier policy. -/
def Policy.wax : Policy where
  valid := Identifier.isValid
  valid_suffix := waxIsValid_suffix

end Silmaril.Wasm.Wax.Full.Decompile.Names
