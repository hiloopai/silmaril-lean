module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BinOp.Defs

@[expose] public section

/-! # Proofs: production decompile of the binary operator profile

The integer type and the operator range over finite inductive types. After case analysis, which
includes the signedness of `div`, `rem` and `shr`, each of the 30 instances is closed by kernel
evaluation of the production decompiler: 2 integer types times 15 operators, which are the 12
`IntBinOp` constructors with the three signed ones split two ways. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

theorem decompile_binOp (t : Silmaril.Wasm.IntType) (o : Silmaril.Wasm.IntBinOp) :
    Convert.decompile (binOpMod t o) = .ok (binOpAst t o) := by
  cases t <;> cases o <;> (try rename_i s; cases s) <;> with_unfolding_all rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param
