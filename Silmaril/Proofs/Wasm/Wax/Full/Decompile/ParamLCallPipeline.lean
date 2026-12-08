module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallLower.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallBody.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallValid.Thms

/-! Production resolution and validation after lowering an `LCall` module. -/

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LCallPipelineP

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

private theorem pipeline_of_lowerModule (fs : List (String × LCFn)) (ht : LCTyped fs)
    (hnd : (fs.map Prod.fst).Nodup) (p : Module Loc)
    (hl : Lower.lowerModule p = .ok (multiLowered (lcFns fs))) :
    Pipeline.toOutput {} p = .ok (lcOutput fs) := by
  have ho := resolve_lcFns fs fun _ hq => ht.callsBelow hq
  have hv :=
    (validate_lcOutput fs ht (Lower.customDescriptorsOn p (Pipeline.moduleOptions {}))).2 hnd
  have hm : Pipeline.moduleOptions {} = {} := rfl
  have hr : Pipeline.resolveOptions {} = {} := rfl
  simp only [Pipeline.toOutput, hm, hr, hl, ho, Except.mapError, bind, Except.bind]
  rw [hm] at hv
  simp [hv, pure, Except.pure]

theorem pipeline_of_task (fs : List (String × LCFn)) (ht : LCTyped fs)
    (hnd : (fs.map Prod.fst).Nodup) (hT : Task.lcFnBodies fs) (p : Module Loc)
    (hp : SameUpToLoc p (lcAst fs)) : Pipeline.toOutput {} p = .ok (lcOutput fs) :=
  pipeline_of_lowerModule fs ht hnd p (lowerModule_lcAst_of_task fs hnd hT p hp)

theorem pipeline_total (fs : List (String × LCFn)) (ht : LCTyped fs)
    (hnd : (fs.map Prod.fst).Nodup) (p : Module Loc)
    (hp : SameUpToLoc p (lcAst fs)) : Pipeline.toOutput {} p = .ok (lcOutput fs) :=
  pipeline_of_lowerModule fs ht hnd p
    (lowerModule_lcAst_total fs hnd ((lcTyped_iff fs).1 ht) p hp)

theorem pipeline (fs : List (String × LCFn)) (ht : LCTyped fs)
    (hnd : (fs.map Prod.fst).Nodup) (hd : lcDepth fs + 3 ≤ Elab.dispatchFuel) (p : Module Loc)
    (hp : SameUpToLoc p (lcAst fs)) : Pipeline.toOutput {} p = .ok (lcOutput fs) :=
  pipeline_of_lowerModule fs ht hnd p (lowerModule_lcAst fs hnd ((lcTyped_iff fs).1 ht) hd p hp)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LCallPipelineP
