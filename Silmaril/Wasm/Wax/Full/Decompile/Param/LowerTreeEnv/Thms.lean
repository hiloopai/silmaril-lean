module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTree.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLowerTreeEnv

@[expose] public section

/-! # The operator-tree template imports no globals, in either owner mode

`Lower.lowerModuleAll m opts` collects the module environment twice:
* without owner scopes, `envOut := env0`, from `collectEnv (flattenConditionals m)`;
* with owner scopes, `envOut` comes from `collectEnv (flattenSelected os.primary m)`, with
  `selection := os.primary`.

The driver sets `C.scopeImports := envOut.globals`. For `m = treeAst t e`, every width and
tree:
* `hasConditionalField_treeAst`: the module has no conditional field, so both flattenings
  are the identity (`flattenConditionals_treeAst`, `flattenSelected_treeAst`);
* `collectEnv_treeAst_globals`: **unconditionally**, `collectEnv` succeeds on the template
  and its environment has no globals. The function body `e` is never inspected;
* `collectEnv_treeAst_noOwner` and `collectEnv_treeAst_owner`: so each separately collected
  driver environment exists, for every selection, and has no imported globals;
* `envOut_globals_treeAst_noOwner` and `envOut_globals_treeAst_owner`: the same fact, read
  off any given successful collection.

**Unconditional collection against a conditional globals pass.** Everything above concerns
environment collection, which holds with no hypothesis. The globals pass that follows is
different: the facts that it leaves `defined = []` and the environment unchanged
(`Lower.DriverGlobals.lowerFieldsRec_inert`) hold only *given* that it succeeds, and success is
not shown here. Composing the two gives empty owner-mode and non-owner elaboration globals on
the driver path, conditional on that pass. Only globals are claimed: the other fields of
`envOut` and of `C` (`cfg`, `selection`, `run`) are not described, and nothing says the two
`Elab.run` calls agree. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Lower

theorem hasConditionalField_treeAst (t : Silmaril.Wasm.IntType) (e : OpTree) :
    hasConditionalField (treeAst t e) = false := rfl

theorem flattenConditionals_treeAst (t : Silmaril.Wasm.IntType) (e : OpTree) :
    flattenConditionals (treeAst t e) = treeAst t e :=
  flattenConditionals_of_hasConditionalField (hasConditionalField_treeAst t e)

theorem flattenSelected_treeAst (sel : Selection) (t : Silmaril.Wasm.IntType) (e : OpTree) :
    flattenSelected sel (treeAst t e) = treeAst t e :=
  flattenSelected_of_hasConditionalField sel (hasConditionalField_treeAst t e)

theorem collectEnv_treeAst_globals (t : Silmaril.Wasm.IntType) (e : OpTree) :
    (collectEnv (treeAst t e)).map (·.2.globals) = .ok [] :=
  Proofs.Wasm.Wax.Full.Decompile.ParamLowerTreeEnv.collectEnv_treeAst_globals t e

theorem collectEnv_treeAst_noOwner (t : Silmaril.Wasm.IntType) (e : OpTree) :
    ∃ types env0, collectEnv (flattenConditionals (treeAst t e)) = .ok (types, env0) ∧
      env0.globals = [] :=
  Proofs.Wasm.Wax.Full.Decompile.ParamLowerTreeEnv.collectEnv_treeAst_noOwner t e

theorem collectEnv_treeAst_owner (sel : Selection) (t : Silmaril.Wasm.IntType) (e : OpTree) :
    ∃ types env, collectEnv (flattenSelected sel (treeAst t e)) = .ok (types, env) ∧
      { env with selection := sel }.globals = [] :=
  Proofs.Wasm.Wax.Full.Decompile.ParamLowerTreeEnv.collectEnv_treeAst_owner sel t e

theorem envOut_globals_treeAst_noOwner (t : Silmaril.Wasm.IntType) (e : OpTree)
    {types : List (String × SubType)} {env0 : Elab.ModuleEnv}
    (h : collectEnv (flattenConditionals (treeAst t e)) = .ok (types, env0)) :
    env0.globals = [] := by
  have := collectEnv_treeAst_globals t e
  rw [← flattenConditionals_treeAst t e, h] at this
  exact Except.ok.inj this

theorem envOut_globals_treeAst_owner (sel : Selection) (t : Silmaril.Wasm.IntType) (e : OpTree)
    {types : List (String × SubType)} {env : Elab.ModuleEnv}
    (h : collectEnv (flattenSelected sel (treeAst t e)) = .ok (types, env)) :
    { env with selection := sel }.globals = [] := by
  have := collectEnv_treeAst_globals t e
  rw [← flattenSelected_treeAst sel t e, h] at this
  exact Except.ok.inj this

end Silmaril.Wasm.Wax.Full.Decompile.Param
