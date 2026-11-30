module

public import Silmaril.SSA.RVSDG.ActionScript.Imports.Defs
public import Silmaril.Semantics.Rust.StackedBorrows.Defs

/-! # Imports for Stacked Borrows unique retags and writes -/

@[expose] public section

namespace Silmaril.Languages.Rust.PaperImports.StackedBorrows

open Silmaril.Semantics.Rust.StackedBorrows
open Silmaril.SSA.RVSDG.ActionScript.Imports (Adapter)

inductive Name where
  | retag
  | write
  deriving DecidableEq, Repr

def Operand : Name → Type
  | .retag => Tag
  | .write => Tag × Int

/-- Use the model's tag and integer domains and keep its retag/write observations
and missing-grant faults. Each import performs one model step, swapping
`StackedBorrows.step`'s `Observation × State` return pair to `State × Observation`. -/
def adapter : Adapter Action State Observation Fault where
  Name := Name
  Operand := Operand
  encode
    | .retag parent => ⟨.retag, parent⟩
    | .write via value => ⟨.write, (via, value)⟩
  decode
    | .retag, parent => .retag parent
    | .write, (via, value) => .write via value
  decode_encode action := by cases action <;> rfl
  step state action := (step state action).map Prod.swap

end Silmaril.Languages.Rust.PaperImports.StackedBorrows
