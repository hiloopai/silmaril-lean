module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Decl.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.DeclBot.Defs

@[expose] public section

/-! # Structured code with every stack-polymorphic instruction, dead code included

`fragC p` closes a predicate `p` on the other instructions under `block`, `loop`, `if`,
`try_table` and legacy `try` (its body and handlers). `fragPL` is `fragCL polyFlat`.
`polyFlat` adds every stack-polymorphic instruction (`stackPoly`) to `fragF1`: besides the terminators of `CompleteDead`, these are
`br_table`, `return_call`, `return_call_ref` and `return_call_indirect`. They may appear at
any position and nesting depth, including in dead code after a terminator. -/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

/-- The structured instructions that `fragC` descends into. -/
def nested : BInstr → Bool
  | .block .. | .loop .. | .if .. | .tryTable .. | .try .. => true
  | _ => false

mutual
/-- `p` on the other instructions, closed under `block`, `loop`, `if`, `try_table` and
legacy `try`. -/
def fragC (p : BInstr → Bool) : BInstr → Bool
  | .block _ _ b | .loop _ _ b => fragCL p b
  | .if _ _ t e => fragCL p t && fragCL p e
  | .tryTable _ _ _ b => fragCL p b
  | .try _ _ b cs ca => fragCL p b && fragCC p cs && fragCO p ca
  | i => p i

def fragCL (p : BInstr → Bool) : List BInstr → Bool
  | [] => true
  | i :: is => fragC p i && fragCL p is

/-- The `catch` handlers of a legacy `try`. -/
def fragCC (p : BInstr → Bool) : List (Nat × List BInstr) → Bool
  | [] => true
  | (_, h) :: cs => fragCL p h && fragCC p cs

/-- The `catch_all` handler of a legacy `try`. -/
def fragCO (p : BInstr → Bool) : Option (List BInstr) → Bool
  | none => true
  | some h => fragCL p h
end

/-- `fragF1` and the stack-polymorphic instructions. -/
def polyFlat (i : BInstr) : Bool := fragF1 i || stackPoly i

/-- `fragF1` and every stack-polymorphic instruction, closed under nesting. -/
abbrev fragPL : List BInstr → Bool := fragCL polyFlat

end Silmaril.Wasm.Wax.Full.Validate
