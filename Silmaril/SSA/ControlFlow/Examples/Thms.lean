module

public import Silmaril.SSA.ControlFlow.Examples.Defs
public import Silmaril.SSA.ControlFlow.Native.Thms

public section
namespace Silmaril.SSA.ControlFlow.Examples
open Silmaril.MLIR

/-- The result for both incoming edges, with exact RTL and PC stores.
The RTL budget counts two lookups *after* the entry body. -/
theorem select_agree (c : Bool) (x y : Word) :
    let v := if c then x else y
    let σ := registers c x y
    selectSSA.run eval 2 (inputs c x y) = some (.cons v .nil) ∧
    LambdaRTL.CFG.Cyclic.runFuel model selectRTL 2 σ =
      some (2, v, LambdaRTL.upd (LambdaRTL.upd σ .scratch (σ .cond)) .result v) ∧
    selectPC.run 2 (16, σ) = some (32, LambdaRTL.upd σ .result v) := by
  cases c <;> refine ⟨?_, rfl, rfl⟩ <;>
    simp [selectSSA, CF.Cfg.run, CF.Cfg.runBlock, inputs, Pure.Code.eval, CF.Terminator.eval,
      Arith.Env.get, Pure.i1] <;> rfl

end Silmaril.SSA.ControlFlow.Examples
