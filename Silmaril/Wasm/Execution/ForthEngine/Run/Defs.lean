module

public import Silmaril.Wasm.Modules

/-! # Core Wasm loops around a nullary step function -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Run

abbrev i32 : ValType := .num (.int .i32)

/-- Preserve all status bits. Only zero branches back to the loop. -/
def poll (step : FuncIdx) (scratch : LocalIdx) (back : LabelIdx) : Expr :=
  [.call step, .localTee scratch, .intTestOp .i32 .eqz, .brIf back, .localGet scratch]

/-- Consume one unit of unsigned fuel before calling step. The branch
crosses the conditional's label to reach the loop. -/
def runBody (step : FuncIdx) : Expr :=
  [.loop (.value i32) [.localGet ⟨0⟩, .if_ (.value i32)
    ([.localGet ⟨0⟩, .intConst .i32 1, .intBinOp .i32 .sub, .localSet ⟨0⟩] ++
      poll step ⟨1⟩ ⟨1⟩)
    [.intConst .i32 0]]]

/-- Repeat until step signals a halt or failure. No counter bounds the run. -/
def driveBody (step : FuncIdx) : Expr :=
  [.loop (.value i32) (poll step ⟨0⟩ ⟨0⟩)]

/-- The caller supplies the type index for `(i32) → i32`. -/
def runFunc (ty : TypeIdx) (step : FuncIdx) : Func := ⟨ty, [i32], runBody step⟩

/-- The caller supplies the type index for `() → i32`. -/
def driveFunc (ty : TypeIdx) (step : FuncIdx) : Func := ⟨ty, [i32], driveBody step⟩

end Silmaril.Wasm.Execution.ForthEngine.Run
