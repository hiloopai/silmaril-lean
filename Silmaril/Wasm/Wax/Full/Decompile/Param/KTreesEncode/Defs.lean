module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTrees.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeModuleEncode.Defs

/-! # Framing bounds for the production encoder on `ktreesMod fs`

`ktreesMod fs` (`KTrees.Defs`) has two shared function types, `t_0 = (i32, i32) → i32` and
`t_1 = (i64, i64) → i64`. Function `i` has the type of its width, declares no locals, and its body
is the tree's post-order code. Every function is exported under its name. Production
`encodeModule?` writes the type (1), function (3), export (7) and code (10) sections. Every
other section is empty and omitted.

The code of a tree is reused from the `XTree` encoder bounds (`XTreeEncode`) through the
embedding `KTree.toX`, whose code is the tree's own (`KTree.code_toX`). No new instruction
bound is introduced:
* a parameter is `local.get`;
* a literal is an integer constant;
* an operator is an integer binary operator;
* a call is `call j` after its two operands.

The section bodies are framed by `encSection`, whose `encU32` needs each body below `2 ^ 32`.
The two bounds stated here are upper bounds on the bodies that grow with `fs`:
* **export section** (`kModExportBound`): the count (at most 5 bytes) and, per function,
  `xExportEntryBound name`, which is `utf8ByteSize + 11`;
* **code section** (`kModCodeBound`): the count and, per function, `kCodeEntryBound`. That is
  the `encU32` size prefix (at most 5), the empty locals vector (1), the instructions
  (`xBound c.toX`) and `end` (1).
The type section is a fixed 15 bytes and the function section is one byte per function. Both
are within the code bound's count.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

/-- A `KTree` as an `XTree` with the same code: parameters are locals `0` and `1`. -/
def KTree.toX {t : Silmaril.Wasm.IntType} : KTree t → XTree
  | .param k => .local k.val
  | .lit b => .int t b
  | .bin o a b => .bin t o a.toX b.toX
  | .call j a b => .call j [a.toX, b.toX]

/-- Upper bound on the code entry of a function: the size prefix, the empty locals vector, the
instructions and `end`. -/
def kCodeEntryBound (f : KFn) : Nat := xBound f.2.toX + 7

/-- Upper bound on the export-section body: the count and the entries. -/
def kModExportBound (fs : List (String × KFn)) : Nat :=
  5 + (fs.map fun p => xExportEntryBound p.1).sum

/-- Upper bound on the code-section body: the count and the entries. -/
def kModCodeBound (fs : List (String × KFn)) : Nat :=
  5 + (fs.map fun p => kCodeEntryBound p.2).sum

/-- A kernel-checked sample: mixed widths, a forward call, a self-call, a rotation, and negative
and positive literals. -/
def ktreesSample : List (String × KFn) :=
  [("f", ⟨.i32, .call 1 (.param 0) (.lit 7)⟩),
   ("g", ⟨.i32, .bin .rotl (.param 1) (.lit (BitVec.ofInt 32 (-3)))⟩),
   ("h", ⟨.i64, .bin .add (.call 2 (.param 0) (.param 1)) (.lit (BitVec.ofInt 64 (-1)))⟩)]

/-- The production encoder's bytes for `ktreesMod ktreesSample`. -/
def ktreesSampleBytes : List UInt8 :=
  [0, 97, 115, 109, 1, 0, 0, 0, 1, 13, 2, 96, 2, 127, 127, 1, 127, 96, 2, 126, 126, 1, 126, 3, 4,
   3, 0, 0, 1, 7, 13, 3, 1, 102, 0, 0, 1, 103, 0, 1, 1, 104, 0, 2, 10, 30, 3, 8, 0, 32, 0, 65, 7,
   16, 1, 11, 7, 0, 32, 1, 65, 125, 119, 11, 11, 0, 32, 0, 32, 1, 16, 2, 66, 127, 124, 11]

end Silmaril.Wasm.Wax.Full.Decompile.Param
