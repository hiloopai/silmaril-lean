module

public import Silmaril.Calculi.Forth.Typed.Integer.Thms
public import Silmaril.Calculi.Forth.Typed.Bounds.Thms

/-! # A computable fuel budget for finite integer Forth text -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Typed.Integer

variable {text : String} {i : Shape Kind}

/-- One additional step halts the machine after the last instruction. -/
def Expanded.budget (c : Expanded text i) : Nat := c.code.cost + 1

theorem Expanded.interpret_of_ge (c : Expanded text i) (x : Stack spec i)
    {fuel : Nat} (hf : c.budget ≤ fuel) :
    Concrete.interpret text fuel x.val = .ok (c.denote x).val := by
  have hr := run_stable (c.code.run_cost (primitive_safe c.program) x) hf
  simp only [Concrete.interpret, c.parsed, Concrete.Program.run, hr, Expanded.denote]

end Silmaril.Calculi.Forth.Typed.Integer
