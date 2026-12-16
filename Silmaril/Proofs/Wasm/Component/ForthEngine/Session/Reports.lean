module

public import Silmaril.Wasm.Component.ForthEngine.Session.Defs

/-! # Terminal integer observations, including negative status values -/

public section
namespace Silmaril.Wasm.ForthEngineComponent.Proofs

open Component Component.Reference Component.Reference.DirectLift Execution.Core

private theorem reports {x : SimpleExport} {v : Execution.Core.Val} {y : Flat} {w : Component.Val}
    (flat : [v].mapM SingleThreaded.toFlat? = some [y]) (lift : liftArgs x.ty.results [y] = some [w])
    (out : CallOutcome) :
    Reports x out (.values [v]) ↔ out = .resolved (some [toRefVal w]) := by
  rcases out with (_ | vs) | _ | _ <;> simp [Reports, flat, lift]

theorem reports_status (e : Method) (h : e.result = .s32) (x : BitVec 32) (out : CallOutcome) :
    Reports e.export_ out (.values [.i32 x]) ↔ out = .resolved (some [.int .s32 x.toInt]) := by
  apply reports (y := .i32 x) (w := .s32 x) rfl _ out
  unfold Method.export_
  rw [h]
  rfl

theorem reports_index (e : Method) (h : e.result = .u32) (x : BitVec 32) (out : CallOutcome) :
    Reports e.export_ out (.values [.i32 x]) ↔ out = .resolved (some [.int .u32 x.toNat]) := by
  apply reports (y := .i32 x) (w := .u32 x) rfl _ out
  unfold Method.export_
  rw [h]
  rfl

theorem reports_peek (x : BitVec 64) (out : CallOutcome) :
    Reports (Method.call .peek).export_ out (.values [.i64 x]) ↔
      out = .resolved (some [.int .s64 x.toInt]) :=
  reports (y := .i64 x) (w := .s64 x) rfl rfl out

end Silmaril.Wasm.ForthEngineComponent.Proofs
