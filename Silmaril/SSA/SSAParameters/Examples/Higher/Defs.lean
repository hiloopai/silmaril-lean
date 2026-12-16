module

public import Silmaril.SSA.SSAParameters.Evaluation.Thms

/-! Return a closure and apply it after the invocation that created it has finished. -/

@[expose] public section

namespace SSA.Parameters.Higher.Examples

inductive Block where
  | maker
  | saved
  | receiver
  deriving DecidableEq

instance : Fintype Block :=
  ⟨{.maker, .saved, .receiver}, by intro b; cases b <;> simp⟩

/-- Main passes the result of maker to receiver. Receiver invokes its parameter.
Replacing this indirect call by a reference to the code alone loses the environment. -/
def escape (direct : Bool) : Program Block Nat where
  body
    | none => some (.app (.label .receiver) (.app (.label .maker) (.param none)))
    | some .maker => some (.label .saved)
    | some .saved => some (.param (some .maker))
    | some .receiver => some (.app
        (if direct then .label .saved else .param (some .receiver)) (.const 0))

def parent : Block → Option Block
  | .saved => some .maker
  | _ => none

end SSA.Parameters.Higher.Examples
