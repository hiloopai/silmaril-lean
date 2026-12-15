module

public import Silmaril.SSA.Krishnaswami.Iter.Syntax.Defs
public import Silmaril.Machine.MachineIR.LambdaSSA

/-! Instantiation of Neel Krishnaswami's intrinsically typed λ_iter.
The bounded export uses cases only. No iteration equation is assumed. -/

@[expose] public section
namespace Silmaril.Machine.MachineIR.Iter

abbrev inputTy : _root_.SSA.Ty SSA.Base := .base .state
abbrev outputTy : _root_.SSA.Ty SSA.Base := .sum inputTy (.base .failure)

/-- A PC test is pure. Executing an instruction or reporting a missing
entry has the impure effect. Both operations consume the current snapshot. -/
abbrev sig : _root_.SSA.Sig where
  Base := SSA.Base
  POp := Silmaril.X86.Word
  EOp := Option Row
  psrc _ := inputTy
  ptrg _ := .sum inputTy inputTy
  esrc _ := inputTy
  etrg _ := outputTy

abbrev Transfer (Γ : _root_.SSA.Ctx sig) := _root_.SSA.Tm sig .imp (inputTy :: Γ) outputTy

def dispatch (Γ : _root_.SSA.Ctx sig) : Table → Transfer Γ
  | [] => .eop none (.var .z)
  | (pc, row) :: rest =>
    .case (.pop pc (.var .z)) (.eop (some row) (.var .z)) (dispatch (inputTy :: Γ) rest)

def program (Γ : _root_.SSA.Ctx sig) (t : Table) : Nat → Transfer Γ
  | 0 => .inl (.var .z)
  | k + 1 => .case (dispatch Γ t) (program (inputTy :: Γ) t k) (.inr (.var .z))

/-- Structural readback of the generated fragment. Non-head variables and
other constructors (including unbounded iteration) are explicitly refused. -/
def readback {ε : _root_.SSA.Eff} {Γ : _root_.SSA.Ctx sig} {A : sig.Ty} :
    _root_.SSA.Tm sig ε Γ A → Option (Silmaril.Isotope.LambdaSSA.Tm SSA.Atom)
  | .var .z => some (.var 0)
  | .pop pc a => (readback a).map (.op (.test pc))
  | .eop row a => (readback a).map (.op (row.elim .miss .execute))
  | .inl a => (readback a).map .inl
  | .inr a => (readback a).map .inr
  | .case a l r => do return .case (← readback a) (← readback l) (← readback r)
  | _ => none

end Silmaril.Machine.MachineIR.Iter
