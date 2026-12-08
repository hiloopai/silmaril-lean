module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Decl.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteTail.Defs

@[expose] public section

/-! # Structured code with terminators at the end of any body

`fragNT` widens `fragF2T` (`CompleteTail.Defs`): each `block`, `loop`, `if` arm and
`try_table` body may itself end in a terminator (`termPoly`: `unreachable`, `br`,
`return`, `throw`, `throw_ref`), at any nesting depth. As in `fragF2T`, a terminator only
ends a sequence: there is no dead code after it. A structured instruction whose body ends in
a terminator still produces its declared results, so the enclosing sequence stays on value
operands. -/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

mutual
/-- `fragF1` closed under `block`, `loop`, `if` and `try_table` with `fragNT` bodies. -/
def fragN : BInstr → Bool
  | .block _ _ b | .loop _ _ b => fragNT b
  | .if _ _ t e => fragNT t && fragNT e
  | .tryTable _ _ _ b => fragNT b
  | i => fragF1 i

/-- `fragN` code, optionally ending in one terminator. -/
def fragNT : List BInstr → Bool
  | [] => true
  | [i] => fragN i || termPoly i
  | i :: is => fragN i && fragNT is
end

end Silmaril.Wasm.Wax.Full.Validate
