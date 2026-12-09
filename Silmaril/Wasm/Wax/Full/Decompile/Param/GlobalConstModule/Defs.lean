module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstFieldPasses.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerDriverConst.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerPost.Defs

@[expose] public section

/-! # Production module lowering of the located constant-global module

`gConstFieldCtxAt b ls gl` is the field context that production `Lower.lowerModuleAll` builds for
`gConstAstAt b ls gl` under the default options `{}`. It is built from the module itself with the
production registry and reuse functions (`Elab.configWith (Lower.funcRefsOf …)`,
`Lower.lanesWith`, `Lower.Reuse.top`), not from assumed defaults. The environment is the
module's `collectEnv` result, which is the constant template's `(constEnvTypes, constEnv)`. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The field context of `lowerModuleAll (gConstAstAt b ls gl) {}`. -/
def gConstFieldCtxAt (b : BitVec 32) (ls : ConstLocs) (gl : GReadLocs) : Lower.FieldCtx :=
  let m := gConstAstAt b ls gl
  let cfgOf (run : List (Located (ModuleField Loc))) : Elab.Config :=
    Elab.configWith (Lower.funcRefsOf run false) false
  let reuse : Lower.Reuse := { Lower.Reuse.top m (Lower.Reuse.sigsOf m) with visibleSigs := none }
  { types := constEnvTypes, env0 := constEnv, cfg := cfgOf m, cfgOf,
    lanes := Lower.lanesWith
      { elems := constEnv.elems.map (·.1),
        describes := constEnvTypes.filterMap fun (n, st) => st.describes.map fun d => (n, d.desc) },
    info := { Lower.typeInfo constEnvTypes with remap := reuse.remap }, opts := {}, module_ := m,
    selection := fun _ => none, reuse, scopeImports := constEnv.globals, run := 0 }

/-- The fields of the second pass's output, with the identity remap: the type, global and
function fields of `gConstLowered s`. -/
def gConstOut (s : String) : List Target.Text.ModuleField :=
  [gConstTypesField, .global (some "g_0") ⟨false, .i32⟩ [.const (.i32 s)] [], gConstFuncField id]

end Silmaril.Wasm.Wax.Full.Decompile.Param
