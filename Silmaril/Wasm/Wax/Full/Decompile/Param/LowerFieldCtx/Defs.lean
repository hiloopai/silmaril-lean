module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerDriver.Defs

@[expose] public section

/-! # The field-lowering context of the constant template

`constFieldCtx b` is the `Lower.FieldCtx` that `Lower.lowerModuleAll (constAst b) {}` passes to
`lowerFields`, written with the values the earlier driver stages compute
(`Param/LowerDriver`, `LowerFeatures`, `LowerConfig`, `LowerReuse`): the types `constEnvTypes`,
the environment `constEnv`, custom descriptors off, no owner scopes. Its configuration, lanes,
type information and reuse scope are the production expressions applied to those values. The
equation is `lowerModuleAll_constAst_fields` in `LowerFieldCtx/Thms.lean`.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Lower

/-- The field-lowering context of `constAst b` (before the first pass sets `globalsOnly`). -/
def constFieldCtx (b : BitVec 32) : FieldCtx :=
  let m := constAst b
  let cfgOf (run : List (Located (ModuleField Loc))) : Elab.Config :=
    Elab.configWith (funcRefsOf run false) false
  let reuse : Reuse := { Reuse.top m (Reuse.sigsOf m) with visibleSigs := none }
  { types := constEnvTypes, env0 := constEnv, cfg := cfgOf m, cfgOf,
    lanes := Lower.lanesWith
      { elems := constEnv.elems.map (·.1),
        describes := constEnvTypes.filterMap fun (n, st) => st.describes.map fun d => (n, d.desc) },
    info := { typeInfo constEnvTypes with remap := reuse.remap }, opts := {}, module_ := m,
    selection := fun _ => none, reuse, scopeImports := constEnv.globals, run := 0 }

end Silmaril.Wasm.Wax.Full.Decompile.Param
