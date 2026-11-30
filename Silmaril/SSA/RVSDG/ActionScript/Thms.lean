module

public import Silmaril.SSA.RVSDG.ActionScript.Defs
import Silmaril.Proofs.SSA.RVSDG.ActionScript.Agreement

public section

namespace Silmaril.SSA.RVSDG.ActionScript

universe u v w x
variable {V S : Type u} {Op : Dialect.{u, v} V S}
variable {value : V → Type w} {snapshot : S → Type w} {state : S} {A B C : List V}
variable {M : Type (max u w) → Type x} [Monad M]

local notation "Val" => PortType.Val value snapshot

/-- Evaluation of the numbered graph preserves the whole boundary computation
for every typed finite script and every supplied operation interpretation. -/
theorem run_lower (step : ∀ {ins outs}, Op ins outs → Tuple Val ins → M (Tuple Val outs))
    (script : Script Op state A B) (input : Tuple Val (ports state A)) :
    runGraph step script.lower input = script.interpret step input :=
  Proofs.run_lower step script input

/-- When the current import faults in `Except`, the result is that exact fault
for every well-typed continuation. -/
theorem run_lower_call_error {Fault : Type x}
    (step : ∀ {ins outs}, Op ins outs → Tuple Val ins → Except Fault (Tuple Val outs))
    (op : Op (ports state A) (ports state B)) (rest : Script Op state B C)
    (input : Tuple Val (ports state A)) (fault : Fault) (h : step op input = .error fault) :
    runGraph step (Script.call op rest).lower input = .error fault := by
  rw [run_lower, Script.interpret, h]
  rfl

end Silmaril.SSA.RVSDG.ActionScript
