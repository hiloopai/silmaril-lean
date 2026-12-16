module

public import Silmaril.SSA.MLIR.LLVM.Defs

/-! Closed integer queries such as SQLite's version query. The source is a
candidate in the native MLIR LLVM dialect. An unsupported instruction, even
one unused by the return, prevents validation. -/

@[expose] public section

namespace Silmaril.MLIR.SQLite

open Arith (Width)

def i32 : Width := ⟨32, by decide⟩

namespace Pure

variable {w : Width}

/-- Only the total constant/add/multiply fragment has an Arith lowering. -/
def lower? (src : LLVM.Syntax.Block [] w) : Option (Arith.Block [] w) :=
  src.admit.toOption.bind LLVM.Block.toArith

/-- Compare the returned bits after admission of the entire closed body. -/
def check (src : LLVM.Syntax.Block [] w) (dst : Arith.Block [] w) : Bool :=
  decide ((lower? src).map (fun b => b.denote .nil) = some (dst.denote .nil))

def literal (bits : BitVec w.val) : Arith.Block [] w :=
  .letOp (.constant bits) (.yield .here)

/-- LLVM dialect import of SQLite 3.54.1's sqlite3_libversion_number. -/
def version : LLVM.Syntax.Block [] i32 :=
  .letOp (.constant 3054001) (.ret .here)

end Pure
end Silmaril.MLIR.SQLite
