module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatLeafText.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BodyModuleParse.Defs

@[expose] public section

/-! # Float-leaf statements in the parameterless `run` module

`FStmt` is a statement whose expression is a float leaf (`floatWax t b`, any float type and bit
pattern):
* `ret t b`: `return <leaf>;`. The renderer prints the leaf at level `pAssign` (2).
* `leaf t b`: `<leaf>;`. The renderer prints the leaf at level `pStmt` (1).

`FStmt.text` is the printed statement without `;`. `FStmt.kinds` is its token kinds, built from
`fleafKinds`. `FStmt.wax` is the expected statement.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- A float-leaf statement. -/
inductive FStmt where
  | ret (t : Silmaril.Wasm.FloatType) (b : BitVec t.width)
  | leaf (t : Silmaril.Wasm.FloatType) (b : BitVec t.width)

/-- The printed statement, without its `;`. -/
def FStmt.text : FStmt → List Char
  | .ret t b => "return ".toList ++ fleafText t 2 b
  | .leaf t b => fleafText t 1 b

/-- The statement's token kinds, without its `;`. -/
def FStmt.kinds : FStmt → List Token
  | .ret t b => .return_ :: fleafKinds t 2 b
  | .leaf t b => fleafKinds t 1 b

/-- The expected statement. -/
def FStmt.wax : FStmt → Instr Loc
  | .ret t b => Convert.mk (.return_ (some (floatWax t b)))
  | .leaf t b => floatWax t b

end Silmaril.Wasm.Wax.Full.Decompile.Param
