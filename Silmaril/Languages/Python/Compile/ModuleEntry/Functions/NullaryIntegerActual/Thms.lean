module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.NullaryIntegerActual.Defs

public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.NullaryIntegerActual

open Core.Closure (Layout Slot Value)
open Core.Closure.Executor (Body)

theorem settle_one (callee : String) (value first : Int) :
    Plan.settle ⟨callee, first, none⟩ (.int value) = .ok (.int (value + first)) := rfl

theorem settle_two (callee : String) (value first second : Int) :
    Plan.settle ⟨callee, first, some second⟩ (.int value) = .ok (.int (value + first + second)) := rfl

theorem settle_none (plan : Plan) : plan.settle .none = .error .unsupportedAugmentedAssignment := rfl

theorem emit_two {layout : Layout} (callee : String) (first second : Int)
    (destination scratch : Slot layout) (next : Body layout) :
    Plan.emit ⟨callee, first, some second⟩ destination scratch next =
      .call destination (.readGlobal callee) []
        (.store scratch (.literal (.int first))
          (.store destination (.augment .add destination scratch)
            (.store scratch (.literal (.int second))
              (.store destination (.augment .add destination scratch) next)))) := rfl

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.NullaryIntegerActual
