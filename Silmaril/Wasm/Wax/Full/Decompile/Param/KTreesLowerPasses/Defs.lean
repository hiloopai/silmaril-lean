module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerPrefix.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesResolve.Defs

@[expose] public section

/-! # The lowering driver's field context on the located `ktreesAst`-profile module

`kFieldCtxAt fs T0 T1 Ls` is the field context production `Lower.lowerModuleAll` builds for
`ktreesAstAt fs T0 T1 Ls` with the default options: the environment `kEnvAt`, the configuration
from its function references, the lanes, the type information and the reuse scope. It is the
`ktreesAst` analogue of `constFieldCtxAt`.

`KFnLowers C i f name L` is the **per-function success equation** of the second field pass.
For function `i`'s located field, production elaboration of its body succeeds in the
environment the driver gives that body, and production `lowerFuncWith` returns exactly
`kfnLowered i f name`. Body elaboration (direct calls) is a separate lane. Here this is a
premise.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The field context of the located module, as the driver builds it. -/
def kFieldCtxAt (fs : List (String × KFn)) (T0 T1 : KTyLocs) (Ls : List KFnLocs) :
    Lower.FieldCtx :=
  let m := ktreesAstAt fs T0 T1 Ls
  let cfgOf (run : List (Located (ModuleField Loc))) : Elab.Config :=
    Elab.configWith (Lower.funcRefsOf run false) false
  let reuse : Lower.Reuse := { Lower.Reuse.top m (Lower.Reuse.sigsOf m) with visibleSigs := none }
  { types := kTypesAt T0 T1, env0 := kEnvAt fs T0 T1 Ls, cfg := cfgOf m, cfgOf,
    lanes := Lower.lanesWith
      { elems := (kEnvAt fs T0 T1 Ls).elems.map (·.1),
        describes := (kTypesAt T0 T1).filterMap fun (n, st) =>
          st.describes.map fun d => (n, d.desc) },
    info := { Lower.typeInfo (kTypesAt T0 T1) with remap := reuse.remap }, opts := {},
    module_ := m, selection := fun _ => none, reuse,
    scopeImports := (kEnvAt fs T0 T1 Ls).globals, run := 0 }

/-- **The per-function success equation** of the second pass. Production elaboration of function
`i`'s located body, in the environment `E` without globals and under the configuration of `C`,
returns some typed body and store. Production `lowerFuncWith` on them, with the field's own
name, type use, signature and export attribute, returns exactly `kfnLowered i f name`. -/
def KFnLowers (C : Lower.FieldCtx) (E : Elab.ModuleEnv) (i : Nat) (f : KFn) (name : String)
    (L : KFnLocs) : Prop :=
  match (kfnAt i f name L).desc with
  | .func n typ (some s) (label, body) attrs =>
    ∃ typed store,
      Elab.run { E with globals := [] }
        (Elab.elabFuncWith C.cfg (s.params.map (·.desc)) s.results body L.field label) =
        .ok (typed, store) ∧
      Lower.lowerFuncWith C.lanes ⟨store, { C.info with sideRemap := fun _ _ => none }⟩ n typ
        (some s) typed attrs label = .ok (kfnLowered i f name)
  | _ => False

end Silmaril.Wasm.Wax.Full.Decompile.Param
