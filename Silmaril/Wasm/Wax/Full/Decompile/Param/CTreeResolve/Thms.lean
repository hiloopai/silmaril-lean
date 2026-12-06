module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeResolve.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTree.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeResolve.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCTreeResolve

@[expose] public section

/-! # Production resolve-and-project of every lowered constant-tree module

For every integer type `t` (`i32` and `i64`) and every `c : CTree t`, production `resolveToCore`
(the production `Resolve.module_`, then `Bridge.toCoreModule`) of `ctreeLowered t c` returns
exactly `treeMod t c.code`. That is the original Wasm module whose body is the tree's post-order
stack code. Here `c` ranges over parameters, constants of every bit pattern, and all fifteen
integer binary operators. There are no hypotheses.

Each constant leaf `t.const "s"`, with `s = Literal.intSpelling b`, resolves back to exactly `b`.
The resolver reads `s` as `b.toNat` (`intBits_intSpelling`, at width 32 or 64), and Bridge maps the
resulting unsigned word back to `b`. So, unlike `resolveToCore_constLowered`, there is no
hypothesis that the literal reader succeeds.

`OpTree.toC` recovers the constant-free case: `ctreeLowered_toC` and
`resolveToCore_ctreeLowered_toC`,
which is `resolveToCore_treeLowered`.

Not covered: that production lowering of `ctreeAst t c` produces `ctreeLowered t c`. That is the
separately tracked obligation `Task.lowerCTree` (`CTreeLower.Defs`), which this theorem does not
assume. `CTreeResolve.Tests` checks it on samples. Also not covered: parsing, lexing and bytes.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **Resolve and project the lowered constant-tree module**: production `resolveToCore` returns
the original Wasm module. -/
theorem resolveToCore_ctreeLowered (t : Silmaril.Wasm.IntType) (c : CTree t) :
    resolveToCore (ctreeLowered t c) = .ok (treeMod t c.code) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeResolve.resolveToCore_ctree t c

/-- The embedding of constant-free trees keeps the lowered module. -/
theorem ctreeLowered_toC (t : Silmaril.Wasm.IntType) (e : OpTree) :
    ctreeLowered t e.toC = treeLowered t e :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeResolve.ctreeLowered_toC t e

/-- The constant-free case is `resolveToCore_treeLowered`. -/
theorem resolveToCore_ctreeLowered_toC (t : Silmaril.Wasm.IntType) (e : OpTree) :
    resolveToCore (treeLowered t e) = .ok (treeMod t (e.code t)) := by
  rw [← ctreeLowered_toC, ← code_toC]; exact resolveToCore_ctreeLowered t e.toC

end Silmaril.Wasm.Wax.Full.Decompile.Param
