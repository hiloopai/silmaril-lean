module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerPasses.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesLowerPasses

/-! # Production lowering of the located `ktreesAst`-profile module, from per-function equations

This reduces the lowering obligation `Task.lowerKTrees fs` to one success equation per function,
`KFnLowers` (`KTreesLowerPasses.Defs`): production elaboration of that function's body followed
by production `lowerFuncWith`. Every other stage of production `Lower.lowerModule` is proved,
at every location.

* **The first pass, exactly** (`lowerFields_first_ktreesAstAt`). The globals-only pass outputs
  the two type fields `ktypeField .i32` and `ktypeField .i64`, with the environment unchanged.
* **The second pass** (`lowerFields_second_ktreesAstAt`). It needs a context with no owner
  scopes and no form collection, no globals in scope, and the per-function equations. Its output
  is both type fields, then `kfnLowered i f name` for every function in order. Each function
  field appends exactly its lowered field, with no start or guarded-export fields.
* **The driver** (`lowerModule_ktreesAstAt_of`). Production `Lower.lowerModule` on
  `ktreesAstAt fs T0 T1 Ls` returns **exactly `ktreesLowered fs`**. It uses the stage equations
  of #9192 and #9204, both passes, and the post-pass: no `rec` sentinel, no synthesized type or
  declarative segment, reordering the identity, no feature fields. Its premises are
  `Ls.length = fs.length`, distinct export names (`checkModule`), and `KFnLowers` for every
  function in the driver's own context `kFieldCtxAt` and environment `kEnvAt`.
* **The obligation** (`lowerKTrees_of`). `Task.lowerKTrees fs` follows from distinct export
  names and the per-function equations at every location record the parser can produce. The
  latter come from the inversion `ktreesAstAt_of_sameUpToLoc`, with `BodiesOk`.

**Not covered: discharging `KFnLowers`.** That is production elaboration of each body (direct
calls against `kEnvAt`: 447394cd's lane) and `lowerFuncWith` on its typed result. It is where
the profile's remaining conditions belong: `callsOk` and the nesting-depth bound of
`Elab.dispatchFuel`. With `Elab.dispatchFuel = 100000`, `Task.lowerKTrees fs` is false for a
deep enough tree (#8720). So `∀ fs, Task.lowerKTrees fs` is not claimed. No production code is
changed.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

variable (fs : List (String × KFn)) (T0 T1 : KTyLocs) (Ls : List KFnLocs)

/-- **The first pass, exactly.** -/
theorem lowerFields_first_ktreesAstAt (C : Lower.FieldCtx) (hg : C.globalsOnly = true)
    (E : Elab.ModuleEnv) :
    Lower.lowerFields C (ktreesAstAt fs T0 T1 Ls) { env := E } =
      .ok { env := E, out := [ktypeField .i32, ktypeField .i64],
            prov := [.leaf C.run, .leaf C.run] } :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerPasses.lowerFields_first_of fs T0 T1 Ls C hg E

/-- **The second pass**, from the per-function success equations. -/
theorem lowerFields_second_ktreesAstAt (C : Lower.FieldCtx) (E : Elab.ModuleEnv)
    (hg : C.globalsOnly = false) (hown : C.opts.owners = none) (hcol : C.opts.collectForms = false)
    (hag : C.allGlobals = []) (hEg : E.globals = [])
    (hK : ∀ y ∈ fs.zipIdx.zip Ls, KFnLowers C E y.1.2 y.1.1.2 y.1.1.1 y.2) :
    ∃ P, Lower.lowerFields C (ktreesAstAt fs T0 T1 Ls) { env := E } =
      .ok { env := E,
            out := [ktypeField .i32, ktypeField .i64] ++
              (fs.zipIdx.zip Ls).map (fun y => kfnLowered y.1.2 y.1.1.2 y.1.1.1),
            prov := P } :=
  ⟨_, Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerPasses.lowerFields_second_eq fs T0 T1 Ls C E
    hg hown hcol hag hEg hK⟩

/-- **The driver**: production lowering of the located module is exactly `ktreesLowered fs`. -/
theorem lowerModule_ktreesAstAt_of (hlen : Ls.length = fs.length)
    (hnd : (fs.map Prod.fst).Nodup)
    (hK : ∀ y ∈ fs.zipIdx.zip Ls,
      KFnLowers (kFieldCtxAt fs T0 T1 Ls) (kEnvAt fs T0 T1 Ls) y.1.2 y.1.1.2 y.1.1.1 y.2) :
    Lower.lowerModule (ktreesAstAt fs T0 T1 Ls) = .ok (ktreesLowered fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerPasses.lowerModule_at_of fs T0 T1 Ls hlen hnd hK

/-- **The lowering obligation**, from distinct export names and the per-function equations. -/
theorem lowerKTrees_of (hnd : (fs.map Prod.fst).Nodup)
    (hF : ∀ T0 T1 Ls, Ls.length = fs.length → BodiesOk fs Ls →
      ∀ y ∈ fs.zipIdx.zip Ls,
        KFnLowers (kFieldCtxAt fs T0 T1 Ls) (kEnvAt fs T0 T1 Ls) y.1.2 y.1.1.2 y.1.1.1 y.2) :
    Task.lowerKTrees fs :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerPasses.lowerKTrees_of fs hnd hF

end Silmaril.Wasm.Wax.Full.Decompile.Param
