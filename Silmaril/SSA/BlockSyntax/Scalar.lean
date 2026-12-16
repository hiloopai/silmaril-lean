module

public import Silmaril.SSA.BlockSyntax.Defs
public import Silmaril.SSA.MLIR.Arith.Thms

/-! # Scalar MLIR arithmetic and isolated region builders -/

@[expose] public section

namespace Silmaril.SSA.BlockSyntax.Scalar

open Silmaril.MLIR.Arith

abbrev backend : Backend where
  Ty := Width
  Ref := Var
  Code := Block
  first := .here
  older := .there
  yield := .yield

variable {Γ : List Width} {w a r : Width}

def constant (v : BitVec w.val) : backend.Op Γ [w] r := .letOp (.constant v)

def binary (op : BinOp) (x y : Var Γ w) : backend.Op Γ [w] r := .letOp (.binary op x y)

def addi (x y : Var Γ w) : backend.Op Γ [w] r := binary .addi x y

def subi (x y : Var Γ w) : backend.Op Γ [w] r := binary .subi x y

def muli (x y : Var Γ w) : backend.Op Γ [w] r := binary .muli x y

/-- The body receives only the explicit argument. -/
def apply (x : Var Γ a) (body : Block [a] w) : backend.Op Γ [w] r := .letRegion x body

end Silmaril.SSA.BlockSyntax.Scalar
