module

public import Silmaril.Wasm.Wax.Full.Compile.Target.Instr.Defs

@[expose] public section

/-! # Pre-order walk of target instructions

`preorderList body` lists every instruction of a body, each before its nested bodies.
For `if` the then-branch comes before the else-branch; for `try` the order is the body,
the catch clauses, then the catch-all. This is the order of opcodes in the binary, so
an instruction's position in this list (its **ordinal**) identifies it independently of
the encoding. `Metadata` keys hints by ordinal.
-/

namespace Silmaril.Wasm.Wax.Full.Target

mutual

/-- The instruction, then its nested instructions. -/
def Instr.preorder {R : Spelling} : Instr R → List (Instr R)
  | i@(.block _ _ b) => i :: preorderList b
  | i@(.loop _ _ b) => i :: preorderList b
  | i@(.if _ _ t e) => i :: (preorderList t ++ preorderList e)
  | i@(.tryTable _ _ _ b) => i :: preorderList b
  | i@(.try _ _ b cs ca) => i :: (preorderList b ++ preorderCatches cs ++ preorderOpt ca)
  | i@(.hinted _ j) => i :: j.preorder
  | i => [i]

def preorderList {R : Spelling} : List (Instr R) → List (Instr R)
  | [] => []
  | i :: is => i.preorder ++ preorderList is

def preorderCatches {R : Spelling} : List (R.Idx × List (Instr R)) → List (Instr R)
  | [] => []
  | (_, b) :: cs => preorderList b ++ preorderCatches cs

def preorderOpt {R : Spelling} : Option (List (Instr R)) → List (Instr R)
  | none => []
  | some b => preorderList b

end

end Silmaril.Wasm.Wax.Full.Target
