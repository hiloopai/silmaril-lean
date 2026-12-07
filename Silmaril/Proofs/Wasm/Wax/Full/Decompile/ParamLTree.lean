module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LTree.Defs

@[expose] public section

/-! # Proofs: agreement of `LTree` with `XTree` and `OpTree` (structural induction) -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LTreeP

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

theorem code_toX {n : Nat} (t : Silmaril.Wasm.IntType) : ∀ c : LTree n, (c.toX t).code = c.code t
  | .local _ => rfl
  | .bin o a b => by simp only [LTree.toX, XTree.code, LTree.code, code_toX t a, code_toX t b]

theorem wax_toL (nl : Nat) : ∀ e : OpTree, (e.toL nl).wax = e.wax
  | .param _ => rfl
  | .bin o a b => by simp only [OpTree.toL, LTree.wax, OpTree.wax, wax_toL nl a, wax_toL nl b]

theorem tcode_toL (nl : Nat) (t : Silmaril.Wasm.IntType) : ∀ e : OpTree,
    (e.toL nl).tcode t = e.tcode t
  | .param _ => rfl
  | .bin o a b => by
    simp only [OpTree.toL, LTree.tcode, OpTree.tcode, tcode_toL nl t a, tcode_toL nl t b]

theorem toX_toL (nl : Nat) (t : Silmaril.Wasm.IntType) : ∀ e : OpTree,
    (e.toL nl).toX t = e.toX t
  | .param _ => rfl
  | .bin o a b => by
    simp only [OpTree.toL, LTree.toX, OpTree.toX, toX_toL nl t a, toX_toL nl t b]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LTreeP
