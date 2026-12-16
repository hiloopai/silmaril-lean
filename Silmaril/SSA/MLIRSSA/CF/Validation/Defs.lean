module

public import Silmaril.SSA.MLIR.CF.Basic

/-! Executable, bounded translation validation for small pure word interfaces. -/

@[expose] public section

namespace Silmaril.MLIRSSA.CF.Validation

open MLIR.Arith (Width Env)
open MLIR.Pure (OpSignature Eval)
open MLIR.CF (Cfg)

def allBelow (test : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => test n && allBelow test n

/-- Visit input tuples without building a list. Worst-case time is exponential
in the total input bit width. -/
def allInputs : (I : List Width) → (Env I → Bool) → Bool
  | [], test => test .nil
  | w :: I, test => allBelow (fun k =>
      allInputs I (fun vs => test (.cons (BitVec.ofNat w.val k) vs))) (2 ^ w.val)

def equal : {R : List Width} → Env R → Env R → Bool
  | _, .nil, .nil => true
  | _, .cons v vs, .cons w ws => decide (v = w) && equal vs ws

variable {O P : OpSignature} {L K : List Width → Type} {I R : List Width}

/-- Exhaustion on either side fails validation. Labels and opcode alphabets
may differ, as may the cost in blocks of the two programs. -/
def check (g : Cfg O L I R) (ev : Eval O) (h : Cfg P K I R) (ew : Eval P)
    (leftFuel rightFuel : Nat) : Bool :=
  allInputs I fun x =>
    match g.run ev leftFuel x, h.run ew rightFuel x with
    | some a, some b => equal a b
    | _, _ => false

end Silmaril.MLIRSSA.CF.Validation
