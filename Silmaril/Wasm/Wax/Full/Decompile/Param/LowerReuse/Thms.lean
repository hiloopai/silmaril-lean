module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerConfig.Thms

/-! # The lowering driver's type-reuse scope on the constant template

After the configuration (`Param/LowerConfig/Thms.lean`), `Lower.lowerModuleAll` builds the
type-reuse scope `Reuse.top m sigs` from the module and its inline signatures
(`sigs = Reuse.sigsOf flat = []`, `sigsOf_constAst`). For `constAst b`, for every `b`:

* `reuseTop_plain`: there are no plain type aliases;
* `reuseTop_sigKey`: no function has an inline signature key;
* `reuseTop_scope`: the scope is the single declared type `t_0` (not in a `rec` group of
  several types), keyed by `Reuse.key [] (() → i32)`.

**Boundary.** `Reuse.key` is declared `partial def` although it is not recursive (its inner
`expand` is structural on its fuel), so it is opaque: `Reuse.key [] (() → i32)` does not reduce
to `some [i32]`. The scope is therefore stated exactly up to that term. Dropping `partial` from
`Reuse.key` (`Lower/Module/Defs.lean`) would make the key reduce; that production edit is
proposed separately and not made here.

Equations on the production definitions, checked by the kernel; no evaluation premise. Field
lowering (`lowerFields`), body lowering and `Elab.run` are not stated here.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

theorem reuseTop_plain (b : BitVec 32) :
    (Lower.Reuse.top (constAst b) (Lower.Reuse.sigsOf (constAst b))).plain = [] := by
  with_unfolding_all rfl

theorem reuseTop_sigKey (b : BitVec 32) (f : String) :
    (Lower.Reuse.top (constAst b) (Lower.Reuse.sigsOf (constAst b))).sigKey f = none := by
  with_unfolding_all rfl

theorem reuseTop_scope (b : BitVec 32) :
    (Lower.Reuse.top (constAst b) (Lower.Reuse.sigsOf (constAst b))).scope =
      ((Lower.Reuse.key [] ⟨[], [.i32]⟩).map (·, "t_0", false)).toList := by
  simp only [constAst, typeName_zero, funcName_zero]
  with_unfolding_all rfl

end Silmaril.Wasm.Wax.Full.Decompile.Param
