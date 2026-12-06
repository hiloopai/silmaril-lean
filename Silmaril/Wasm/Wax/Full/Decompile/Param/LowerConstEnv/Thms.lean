module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerDriver.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Thms

@[expose] public section

/-! # The constant template imports no globals, in either owner mode

The constant counterpart of `LowerTreeEnv`. `Lower.lowerModuleAll m opts` sets
`C.scopeImports := envOut.globals`, where:
* without owner scopes, `envOut := env0` comes from `collectEnv (flattenConditionals m)`;
* with owner scopes, `envOut` is `{ e with selection := os.primary }`, from
  `collectEnv (flattenSelected os.primary m)`.

For `m = constAst b`, every literal, each separately collected environment is exactly
`constEnv` (`collectEnv_constAst`, #8764), whose globals are `[]`:
* `envOut_constAst_noOwner` and `envOut_constAst_owner` give the collected environments;
* `envOut_globals_constAst_noOwner` and `envOut_globals_constAst_owner` give empty imported
  globals in both modes.

**Global inputs only.** The two environments differ in `selection`, and the driver's `C`
differs in `cfg`, `selection` and `run`. Nothing here says the two `Elab.run` calls agree. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Lower

theorem hasConditionalField_constAst (b : BitVec 32) :
    hasConditionalField (constAst b) = false := rfl

theorem flattenSelected_constAst (sel : Selection) (b : BitVec 32) :
    flattenSelected sel (constAst b) = constAst b :=
  flattenSelected_of_hasConditionalField sel (hasConditionalField_constAst b)

theorem envOut_constAst_noOwner (b : BitVec 32) :
    collectEnv (flattenConditionals (constAst b)) = .ok (constEnvTypes, constEnv) := by
  rw [flattenConditionals_constAst, collectEnv_constAst]

theorem envOut_constAst_owner (sel : Selection) (b : BitVec 32) :
    collectEnv (flattenSelected sel (constAst b)) = .ok (constEnvTypes, constEnv) := by
  rw [flattenSelected_constAst, collectEnv_constAst]

theorem envOut_globals_constAst_noOwner (b : BitVec 32) {types : List (String × SubType)}
    {env0 : Elab.ModuleEnv}
    (h : collectEnv (flattenConditionals (constAst b)) = .ok (types, env0)) :
    env0.globals = [] := by
  rw [envOut_constAst_noOwner] at h; cases h; rfl

theorem envOut_globals_constAst_owner (sel : Selection) (b : BitVec 32)
    {types : List (String × SubType)} {env : Elab.ModuleEnv}
    (h : collectEnv (flattenSelected sel (constAst b)) = .ok (types, env)) :
    { env with selection := sel }.globals = [] := by
  rw [envOut_constAst_owner] at h; cases h; rfl

end Silmaril.Wasm.Wax.Full.Decompile.Param
