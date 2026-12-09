module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerBody.Defs

/-! # The elaboration premise of the whole `ktreesAst` profile

`KTreesElabsTo fs` collects the elaboration-side premise `KFnElabsTo` for every function of
`fs`, at every location assignment that the parser can produce: any type-field locations `T0`,
`T1` and any function locations `Ls`, one per function, with `BodiesOk fs Ls`. Each function is
elaborated in the driver's context `kFieldCtxAt` and environment `kEnvAt`.

It is exactly the premise `hE` of `lowerKTrees_of_elabsTo`, named so that the pipeline
statements stay readable. Discharging it belongs to the body-elaboration lane.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

/-- `KFnElabsTo` for every function of `fs`, at every location assignment. -/
def KTreesElabsTo (fs : List (String × KFn)) : Prop :=
  ∀ T0 T1 Ls, Ls.length = fs.length → BodiesOk fs Ls →
    ∀ y ∈ fs.zipIdx.zip Ls,
      KFnElabsTo (kFieldCtxAt fs T0 T1 Ls) (kEnvAt fs T0 T1 Ls) y.1.1.2 y.2

end Silmaril.Wasm.Wax.Full.Decompile.Param
