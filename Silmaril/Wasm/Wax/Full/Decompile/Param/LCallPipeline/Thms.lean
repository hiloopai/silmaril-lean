module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallLower.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallBody.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallValid.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CExprLCall.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLCallPipeline

/-! # Production `toOutput` on the `LCall` family

**The conditional theorem** (`pipeline_lcAst_of_task`). For every module `p` equal to
`lcAst fs` up to locations, production `Pipeline.toOutput {} p` returns exactly `lcOutput fs`:
lowering, then resolution, then Wax's validator, for either value of the custom descriptors flag.

**Lowering is conditional in this form.** The premise `hT : Task.lcFnBodies fs` is the
per-function body obligation of `lowerModule_lcAst_of_task` (`LCallLower`), passed through
unchanged and **not discharged** by `pipeline_lcAst_of_task`.

**The body-discharged theorem** (`pipeline_lcAst`) uses `LCallBody.lowerModule_lcAst`, which
discharges the function-body obligation `Task.lcFnBodies`. It is **not premise-free**: it keeps
the typing premise `ht`, distinct export names `hnd`, and adds exactly `LCallBody`'s premise
`hd : lcDepth fs + 3 ≤ Elab.dispatchFuel`, **forwarded verbatim**. `hd` is a structural depth
condition against production's **fixed internal `Elab` and `Lower` dispatch caps** (both
`dispatchFuel = 100000`; `LCallBody` derives the `Lower` one through `depth_le_elabDepth`). It
is not caller fuel. It goes away only when `LCallBody` is restated against uncapped `Elab` and
`Lower` entry points. `lcCallsOk fs` comes from `ht` by `lcTyped_iff`.

**The other premises**, each from a landed statement:
* `ht : LCTyped fs`: every call targets an existing function of the caller's width
  (`LCallValid`, decidable as `lcCallsOk fs` by `lcTyped_iff`). Resolution needs only the
  in-range part (`LCTyped.callsBelow`); validation needs the width part.
* `hnd`: distinct export names, needed by both lowering and validation.

Beyond the inherited `hd`, no fuel, no size bound and no validator-success premise is added.
The options are `{}`, for which `moduleOptions {} = {}` and `resolveOptions {} = {}` hold by
`rfl`.

**From rendered bytes** (`toOutput_parseBytes_render_lcAst_of_task` and
`toOutput_parseBytes_render_lcAst`): composed with `CExprLCall.parseBytes_render_lcAst_same`,
the rendered text of `lcAst fs`, parsed from its UTF-8 bytes by production `parseBytes`, compiles
to exactly `lcOutput fs`, under the same premises as the corresponding form.

**Not here:** the WAT text, the binary writer and decoding, and any converse for untyped `fs`.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **Production `toOutput` on the `LCall` family, conditional on the lowering obligation
`Task.lcFnBodies fs`**: typed functions with distinct names compile to exactly `lcOutput fs`. -/
theorem pipeline_lcAst_of_task (fs : List (String × LCFn)) (ht : LCTyped fs)
    (hnd : (fs.map Prod.fst).Nodup) (hT : Task.lcFnBodies fs) (p : Module Loc)
    (hp : SameUpToLoc p (lcAst fs)) : Pipeline.toOutput {} p = .ok (lcOutput fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallPipelineP.pipeline_of_task fs ht hnd hT p hp

/-- **From rendered bytes**, still conditional on `Task.lcFnBodies fs`: production `parseBytes`
of the rendered `lcAst fs`, then `toOutput`, returns exactly `lcOutput fs`. -/
theorem toOutput_parseBytes_render_lcAst_of_task (fs : List (String × LCFn)) (ht : LCTyped fs)
    (hnd : (fs.map Prod.fst).Nodup) (hT : Task.lcFnBodies fs) :
    ∃ s p, Render.render (lcAst fs) = .ok s ∧ parseBytes s.toUTF8 = .ok p ∧
      Pipeline.toOutput {} p = .ok (lcOutput fs) :=
  let ⟨s, p, hr, hb, hp⟩ := CExprLCall.parseBytes_render_lcAst_same fs
  ⟨s, p, hr, hb, pipeline_lcAst_of_task fs ht hnd hT p hp⟩

/-- **Production `toOutput` on the `LCall` family, function-body obligation discharged**: typed
functions (`ht`) with distinct names (`hnd`) compile to exactly `lcOutput fs`, under `hd`.
`hd` is `LCallBody`'s structural condition against production's fixed internal `Elab`/`Lower`
dispatch caps, forwarded verbatim; it is not caller fuel. -/
theorem pipeline_lcAst (fs : List (String × LCFn)) (ht : LCTyped fs)
    (hnd : (fs.map Prod.fst).Nodup) (hd : lcDepth fs + 3 ≤ Elab.dispatchFuel) (p : Module Loc)
    (hp : SameUpToLoc p (lcAst fs)) : Pipeline.toOutput {} p = .ok (lcOutput fs) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LCallPipelineP.pipeline fs ht hnd hd p hp

/-- **From rendered bytes**: production `parseBytes` of the rendered `lcAst fs`, then
`toOutput`, returns exactly `lcOutput fs`, under the same premises as `pipeline_lcAst`. -/
theorem toOutput_parseBytes_render_lcAst (fs : List (String × LCFn)) (ht : LCTyped fs)
    (hnd : (fs.map Prod.fst).Nodup) (hd : lcDepth fs + 3 ≤ Elab.dispatchFuel) :
    ∃ s p, Render.render (lcAst fs) = .ok s ∧ parseBytes s.toUTF8 = .ok p ∧
      Pipeline.toOutput {} p = .ok (lcOutput fs) :=
  let ⟨s, p, hr, hb, hp⟩ := CExprLCall.parseBytes_render_lcAst_same fs
  ⟨s, p, hr, hb, pipeline_lcAst fs ht hnd hd p hp⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param
