module

public import Silmaril.Machine.Ghidra.Backends.Codec.Scalar.Defs
import Silmaril.Proofs.Machine.Ghidra.Backends.Codec.Scalar.Correctness

public section

namespace Silmaril.Machine.Ghidra.Backends.Codec.Scalar

open Varint.Codec

/-- The unary lowering agrees with raw p-code and fits its destination.
The supported input sizes ensure that a population count fits in a byte. -/
theorem unary_eq (op : Unary) (d n a : Nat) (size : n ∈ [1, 4, 8])
    (width : op.widths d n = true) (ha : a < modulus n) :
    unary op d n a = op.eval d n a ∧ unary op d n a < modulus d :=
  Proofs.unary_eq op d n a size width ha

/-- The binary lowering agrees with raw p-code and fits its destination.
The width rule permits shift counts wider or narrower than the shifted value. -/
theorem binary_eq (op : Binary) (d n m a b : Nat)
    (width : op.widths d n m = true) (ha : a < modulus n) (hb : b < modulus m) :
    binary op n a b = op.eval n a b ∧ binary op n a b < modulus d :=
  Proofs.binary_eq op d n m a b width ha hb

end Silmaril.Machine.Ghidra.Backends.Codec.Scalar
