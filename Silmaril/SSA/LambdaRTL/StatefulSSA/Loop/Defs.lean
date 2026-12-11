module

public import Silmaril.SSA.LambdaRTL.StatefulSSA.Defs
public import Silmaril.SSA.LambdaRTL.Loop.Defs

/-! # Structured recursive λRTL into operational λSSA -/

@[expose] public section
namespace Silmaril.SSA.LambdaRTL.StatefulSSA

variable {V K F : Type} [DecidableEq K]

/-- Index zero denotes the local handler. Other labels skip that block. -/
def localExit (exit : K → Nat) (k j : K) : Nat :=
  if j = k then 0 else exit j + 1

/-- A loop and a join both bind one handler. Only a loop binds the local
label in the handler itself. Parameter assignments write to the current
store on every transfer, including re-entry. -/
def structured (exit : K → Nat) : Loop.Region V K F → Code V F
  | .br k a => .br (exit k) (value a)
  | .let1 x o r => .let₁ (.op (.write x) (operand o)) (structured exit r)
  | .let2 x y o r => .let₂ (.op .unpair (operand o))
      (.let₁ (.op (.write x) (.var 1)) (.let₁ (.op (.write y) (.var 1)) (structured exit r)))
  | .case o x r y s => .case (.op .split (operand o))
      (assign x (structured exit r)) (assign y (structured exit s))
  | .join r k x t => .cfg (structured (localExit exit k) r) 1
      (fun _ => assign x (structured (fun j => exit j + 1) t))
  | .loop r k x t => .cfg (structured (localExit exit k) r) 1
      (fun _ => assign x (structured (localExit exit k) t))

end Silmaril.SSA.LambdaRTL.StatefulSSA
