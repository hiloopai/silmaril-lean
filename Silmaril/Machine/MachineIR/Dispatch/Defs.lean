module

public import Silmaril.Machine.MachineIR.Plan.Integer.Defs
public import Silmaril.Machine.MachineIR.Plan.Vector.Defs
public import Silmaril.Machine.MachineIR.Plan.Scalar.Defs
public import Silmaril.Machine.MachineIR.Rewrite.Defs

/-! Combined symbolic translation for the MachineIR instruction set.
The successful result carries an executable summary in the selected lane. -/

@[expose] public section
namespace Silmaril.Machine.MachineIR.Dispatch

inductive Summary where
  | bir (block : X86.Bir9.Block)
  | integer (plan : Plan.Integer.Summary)
  | simd (plan : Plan.Vector.Summary)
  | scalar (plan : Plan.Scalar.Summary)

def Summary.eval : Summary → State → Result
  | .bir b => (Op.bir b).eval
  | .integer p => p.eval
  | .simd p => p.eval
  | .scalar p => p.eval

/-- Preserve existing BIR, then try the three complementary translations.
Only translation failure can try another lane. A runtime stop is terminal. -/
def summarize : Op → Option Summary
  | .bir b => some (.bir b)
  | op =>
    match Plan.Integer.summarize op with
    | some p => some (.integer p)
    | none =>
      match Plan.Vector.summarize op with
      | some p => some (.simd p)
      | none => (Plan.Scalar.summarize? op).map .scalar

/-- Strict symbolic translation. A missing summary is explicit. -/
def fromBytes (bytes : List X86.Byte) : Option Summary :=
  (compile bytes).bind summarize

/-- In mixed execution a declined translation retains the original
typed operation. Byte and scope validation still precede dispatch. -/
def backend : Rewrite.Backend := fun op => (summarize op).map Summary.eval

def step (t : Table) := Rewrite.step [backend] t

end Silmaril.Machine.MachineIR.Dispatch
