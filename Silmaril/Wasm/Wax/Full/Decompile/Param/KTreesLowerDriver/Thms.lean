module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerPrefix.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesLowerDriver

/-! # The body-independent lowering-driver stages on the `ktreesAst` profile, at every location

These follow the driver prefix (`KTreesLowerPrefix`). They are production `Lower.lowerModuleAll`'s
stages up to the second field pass, on `ktreesAstAt fs T0 T1 Ls`. Each holds at every location and
for every body, because none of them reads a body.

* **Features.**
  - The module neither declares nor uses custom descriptors.
  - The custom-descriptor gate passes for the driver's declared flag (`false`).
  - The compact-import check passes, and compact imports follow the command line.
  - There are no feature annotations.
* **Configuration.** There are no inline-only signatures (`sigsOf_ktreesAstAt`, since every
  function names its type). The function references are `f_i ↦ t_k`, one per function, in
  order (`funcRefsOf_ktreesAstAt`).
* **Type reuse.** The reuse scope is empty: each declared type has parameters, so it is not
  reusable. The driver's `remap` is therefore the identity on every name, for any visible
  signatures (`remap_ktreesAstAt`). The lowered type uses keep `$t_0` and `$t_1`.
* **The globals-only pass.** It skips every function field, so it equals the pass on the two
  type fields alone (`lowerFields_globals_ktreesAstAt`).

**Not covered.** The second field pass: elaboration of the bodies (direct calls against the
`collectEnv` environment, 447394cd's lane), `lowerFuncWith`, and the post-pass. Production
elaboration also bounds nesting depth (`Elab.dispatchFuel`), so the lowering obligation needs a
depth premise (#8720). `KTreesLowerDriver.Tests` checks, on samples and at the parser's
locations, that production lowering is exactly `ktreesLowered fs`, field by field. That is
executable evidence only. No production code is changed.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

variable (fs : List (String × KFn)) (T0 T1 : KTyLocs) (Ls : List KFnLocs)

theorem declaresCustomDescriptors_ktreesAstAt :
    Lower.declaresCustomDescriptors (ktreesAstAt fs T0 T1 Ls) = false :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerDriver.declaresCustomDescriptors_at fs T0 T1 Ls

theorem usesCustomDescriptors_ktreesAstAt :
    Lower.Check.usesCustomDescriptors (ktreesAstAt fs T0 T1 Ls) = false :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerDriver.usesCustomDescriptors_at fs T0 T1 Ls

theorem checkFeatures_ktreesAstAt (cliOff enabled : Bool) :
    Lower.Check.checkFeatures (ktreesAstAt fs T0 T1 Ls)
      (Lower.declaresCustomDescriptors (ktreesAstAt fs T0 T1 Ls)) cliOff enabled = .ok () :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerDriver.checkFeatures_at fs T0 T1 Ls _ cliOff
    enabled (declaresCustomDescriptors_ktreesAstAt fs T0 T1 Ls)

theorem checkCompactImports_ktreesAstAt (features : List (Feature × Bool)) :
    Lower.DeclaredFeatures.checkCompactImports (ktreesAstAt fs T0 T1 Ls) features = .ok () :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerDriver.checkCompactImports_at fs T0 T1 Ls
    features

theorem compactImportsOn_ktreesAstAt (c : Bool) :
    Lower.DeclaredFeatures.compactImportsOn (ktreesAstAt fs T0 T1 Ls) c = c :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerDriver.compactImportsOn_at fs T0 T1 Ls c

theorem featureAnnotations_ktreesAstAt :
    Lower.featureAnnotations (ktreesAstAt fs T0 T1 Ls) = .ok [] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerDriver.featureAnnotations_at fs T0 T1 Ls

theorem sigsOf_ktreesAstAt : Lower.Reuse.sigsOf (ktreesAstAt fs T0 T1 Ls) = [] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerDriver.sigsOf_at fs T0 T1 Ls

theorem funcRefsOf_ktreesAstAt (cd : Bool) :
    Lower.funcRefsOf (ktreesAstAt fs T0 T1 Ls) cd =
      (fs.zipIdx.zip Ls).map fun y =>
        (Convert.funcName y.1.2, Convert.typeName (tyNum y.1.1.2.1), cd) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerDriver.funcRefsOf_at fs T0 T1 Ls cd

/-- **The driver's remap is the identity** on this module. -/
theorem remap_ktreesAstAt (vs : Option (List (String × FuncType))) (nm : String) :
    ({ Lower.Reuse.top (ktreesAstAt fs T0 T1 Ls) [] with visibleSigs := vs } : Lower.Reuse).remap
      nm = nm :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerDriver.remap_at fs T0 T1 Ls vs nm

/-- **The globals-only pass** skips every function field. -/
theorem lowerFields_globals_ktreesAstAt (C : Lower.FieldCtx) (st : Lower.FieldState) :
    Lower.lowerFields { C with globalsOnly := true } (ktreesAstAt fs T0 T1 Ls) st =
      Lower.lowerFields { C with globalsOnly := true } [ktypeAt .i32 T0, ktypeAt .i64 T1] st :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreesLowerDriver.lowerFields_globals_at fs T0 T1 Ls C st

end Silmaril.Wasm.Wax.Full.Decompile.Param
