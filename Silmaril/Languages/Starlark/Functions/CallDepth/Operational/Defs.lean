module

public import Silmaril.Languages.Starlark.Functions.CallDepth.Defs

public section

namespace Silmaril.Languages.Starlark.Functions.CallDepth

/-- Code activation ignores both the closure object and the active frame's
permission bit. The permission bit of the prospective callee picks a rule. -/
@[expose] def Active (stack : Stack) (code : Code) : Prop :=
  ∃ policy : Bool, Frame.user code policy ∈ stack

/-- The reached stack after a rejected entry is the caller stack, though
Go's diagnostic is recorded at the attempted depth before unwinding. -/
inductive Enters (stack : Stack) : Frame → EStateM.Result Fault Stack Unit → Prop where
  | builtin : Enters stack .builtin (.ok () (stack.push .builtin))
  | recursive {code} : stack.size + 1 ≤ maxDepth →
      Enters stack (.user code true) (.ok () (stack.push (.user code true)))
  | overflow {code} : maxDepth < stack.size + 1 →
      Enters stack (.user code true) (.error (.overflow (stack.size + 1)) stack)
  | nonrecursive {code} : ¬ Active stack code →
      Enters stack (.user code false) (.ok () (stack.push (.user code false)))
  | reentry {code} : Active stack code →
      Enters stack (.user code false) (.error (.reentry code) stack)

end Silmaril.Languages.Starlark.Functions.CallDepth
