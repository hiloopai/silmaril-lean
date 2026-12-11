module

public import Silmaril.Machine.Ghidra.Backends.Scalar.Defs
import Silmaril.Proofs.Machine.Ghidra.Backends.Scalar.Correctness

public section

namespace Silmaril.Machine.Ghidra.Backends.Scalar

open Varint

/-- The unary lowering agrees with raw p-code and fits its destination.
The supported input sizes ensure that a population count fits in a byte. -/
theorem unary_eq (op : Unary) (d n a : Nat) (size : n ∈ [1, 4, 8])
    (width : op.widths d n = true) (ha : a < modulus n) :
    unary op n a = op.eval n a ∧ unary op n a < modulus d :=
  Proofs.unary_eq op d n a size width ha

/-- The binary lowering agrees with raw p-code and fits its destination,
including shifts whose count and input have different widths. -/
theorem binary_eq (op : Binary) (d n m a b : Nat)
    (width : op.widths d n m = true) (ha : a < modulus n) (hb : b < modulus m) :
    binary op n a b = op.eval n a b ∧ binary op n a b < modulus d :=
  Proofs.binary_eq op d n m a b width ha hb

end Silmaril.Machine.Ghidra.Backends.Scalar
