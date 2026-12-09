module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwResolve.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamPwResolve

@[expose] public section

/-! # Resolve and Core projection of the parameter-write lowered target; the conditional pipeline

* `resolveToCore_pwLowered`: production resolution and Core projection (`resolveToCore`) of the
  explicit lowered module `pwLowered t ws e` return exactly `pwMod t ws e`. This holds for every
  integer type, every list of parameter writes and every `OpTree` value. There is **no lowering
  premise**, and no elaboration or typed lowering is involved: the statement starts from the
  explicit lowered module.
* `pwLowered_nil` and `lowerPw_nil_iff`: with no writes, the lowered target is the operator-tree
  lane's `treeLowered t e`, and the premise `Task.lowerPw t [] e` is equivalent to its
  `Task.lowerTree t e`.
* `pipeline_pw_of`: production `RoundTrip.pipeline` (decompile, render, parse, lower, resolve,
  Core projection) returns `pwMod t ws e` itself. This is **strictly conditional** on the
  lowering premise `Task.lowerPw t ws e`, which is not proved here.

These are structural claims about production's pipeline stages. They make no claim about
semantic equivalence, and none about modules outside the parameter-write subprofile. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **Resolve and Core projection** of the explicit lowered target, with no lowering premise. -/
theorem resolveToCore_pwLowered (t : Silmaril.Wasm.IntType) (ws : List (Fin 2 × OpTree))
    (e : OpTree) : resolveToCore (pwLowered t ws e) = .ok (pwMod t ws e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.PwResolveP.resolveToCore_pwLowered t ws e

/-- With no writes, the lowered target is the operator-tree lane's. -/
theorem pwLowered_nil (t : Silmaril.Wasm.IntType) (e : OpTree) :
    pwLowered t [] e = treeLowered t e :=
  Proofs.Wasm.Wax.Full.Decompile.Param.PwResolveP.pwLowered_nil t e

/-- With no writes, the lowering premise is the operator-tree lane's `Task.lowerTree`. -/
theorem lowerPw_nil_iff (t : Silmaril.Wasm.IntType) (e : OpTree) :
    Task.lowerPw t [] e ↔ Task.lowerTree t e :=
  Proofs.Wasm.Wax.Full.Decompile.Param.PwResolveP.lowerPw_nil_iff t e

/-- **The production pipeline returns the module**, conditional on the lowering premise. -/
theorem pipeline_pw_of (t : Silmaril.Wasm.IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree)
    (hL : Task.lowerPw t ws e) : RoundTrip.pipeline (pwMod t ws e) = .ok (pwMod t ws e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.PwResolveP.pipeline_pw_of t ws e hL

/-- The write-free case, conditional on the operator-tree lane's premise. -/
theorem pipeline_pw_nil_of (t : Silmaril.Wasm.IntType) (e : OpTree) (hL : Task.lowerTree t e) :
    RoundTrip.pipeline (pwMod t [] e) = .ok (pwMod t [] e) :=
  pipeline_pw_of t [] e ((lowerPw_nil_iff t e).mpr hL)

/-! ## Kernel-checked representative -/

/-- The write `x_0 = x_0 + x_1`, then the value `x_0`. -/
def pwResWrites : List (Fin 2 × OpTree) := [(0, .bin .add (.param 0) (.param 1))]

/-- **Kernel-checked representative.**
* The module's function body is exactly
  `local.get 0; local.get 1; i32.add; local.set 0; local.get 0`.
* Production `resolveToCore` of the explicit lowered target returns the module, with no lowering
  premise.
* The production pipeline returns the module, given the lowering premise. -/
theorem pwRes_representative :
    (pwMod .i32 pwResWrites (.param 0)).funcs.map (·.body) =
      [[.localGet ⟨⟨0, by decide⟩⟩, .localGet ⟨⟨1, by decide⟩⟩, .intBinOp .i32 .add,
        .localSet ⟨⟨0, by decide⟩⟩, .localGet ⟨⟨0, by decide⟩⟩]] ∧
    resolveToCore (pwLowered .i32 pwResWrites (.param 0)) =
      .ok (pwMod .i32 pwResWrites (.param 0)) ∧
    (Task.lowerPw .i32 pwResWrites (.param 0) →
      RoundTrip.pipeline (pwMod .i32 pwResWrites (.param 0)) =
        .ok (pwMod .i32 pwResWrites (.param 0))) :=
  ⟨rfl, resolveToCore_pwLowered _ _ _, pipeline_pw_of _ _ _⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param
