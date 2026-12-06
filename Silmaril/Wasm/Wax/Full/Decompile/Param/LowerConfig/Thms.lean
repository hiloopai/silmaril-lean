module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerFeatures.Thms

/-! # The lowering driver's elaboration configuration on the constant template

After the feature checks (`Param/LowerFeatures/Thms.lean`), `Lower.lowerModuleAll` builds the
elaboration configuration `cfgOf run = configWith (funcRefsOf run cd) cd`, applied without owner
scopes to the flattened module (which is `constAst b` itself, `flattenConditionals_constAst`), and
the inline signatures `Reuse.sigsOf`. For `constAst b`, for every `b`:

* `sigsOf_constAst`: there is no inline signature (the function names its type `t_0`);
* `funcRefsOf_constAst`: the one function reference is `f_0` of type `t_0`, exact exactly when
  custom descriptors are on;
* `cfgOf_constAst`: so the configuration is `configWith [("f_0", "t_0", cd)] cd`;
* `customDescriptorsOn_constAst_default`: with the default options, `cd = false`.

Equations on the production definitions, checked by the kernel; no evaluation premise. Owner
scopes, `Reuse.top`, `lowerFields`, body lowering and `Elab.run` are not stated here.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

theorem sigsOf_constAst (b : BitVec 32) : Lower.Reuse.sigsOf (constAst b) = [] := by
  with_unfolding_all rfl

theorem funcRefsOf_constAst (b : BitVec 32) (cd : Bool) :
    Lower.funcRefsOf (constAst b) cd = [("f_0", "t_0", cd)] := by
  simp only [constAst, typeName_zero, funcName_zero]
  with_unfolding_all rfl

theorem cfgOf_constAst (b : BitVec 32) (cd : Bool) :
    Elab.configWith (Lower.funcRefsOf (constAst b) cd) cd =
      Elab.configWith [("f_0", "t_0", cd)] cd := by
  rw [funcRefsOf_constAst]

theorem customDescriptorsOn_constAst_default (b : BitVec 32) :
    Lower.customDescriptorsOn (constAst b) {} = false := by
  rw [customDescriptorsOn_constAst]; rfl

end Silmaril.Wasm.Wax.Full.Decompile.Param
