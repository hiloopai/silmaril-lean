module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteTopModel.Defs

@[expose] public section

/-! # The resolved output of the `if` model

`itOutput c a b` is the explicit output of production resolution (`Resolve.module_`) on the
lowered model `itLowered c a b` (`IteTopModel.Defs`). It is the interface for the stages after
resolution: Wax's validator (`Validate.checkModule (itOutput c a b).payload …`) and Wax's writer
(`Binary.outputBytes (itOutput c a b)`).

* `BTree.bcode32 e`: the resolved (binary-spelling) code of an `i32` tree. A parameter `x_k` is
  `local.get k`. An operator, rotations included, is its operands' code followed by
  `binOp (tnum .i32 o)`. A block is an unlabelled binary `block` of value type `i32`.
* `itBcode c a b`: the resolved body. It is the condition's code, then one unlabelled binary
  `if` of value type `i32` around the two branches' code.
* `itPayload c a b`: the resolved module. It has one recursion group with the function type
  `(i32, i32) → i32`, one function of type 0, the export `"run"` of function 0, and one body with
  no declared locals. Every other section is empty.
* `itMetadata`: the `name` section. It names function 0 `f_0`, type 0 `t_0`, and the locals of
  function 0 `x_0`, `x_1`. There are no labels (the `if` and the blocks are unlabelled), no
  target features and no code metadata.
* `itOutput c a b`: the payload, that metadata, and the default encoding (no import groups, with
  label names written).
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The resolved code of an `i32` tree. -/
def BTree.bcode32 : BTree → List Target.BInstr
  | .local k => [.localGet k.val]
  | .bin o a b => a.bcode32 ++ b.bcode32 ++ [.binOp (tnum .i32 o)]
  | .blk e => [.block () (some (.valType .i32)) e.bcode32]

/-- The resolved body of the `if` model. -/
def itBcode (c a b : BTree) : List Target.BInstr :=
  c.bcode32 ++ [.if () (some (.valType .i32)) a.bcode32 b.bcode32]

/-- The resolved module of the `if` model. -/
def itPayload (c a b : BTree) : Target.Module where
  types := [#[(none, { typ := (.func { params := #[(none, .i32), (none, .i32)],
                                       results := #[.i32] }),
                       supertype := none, final := true, descriptor := none, describes := none })]]
  functions := [0]
  exports := [{ name := "run", kind := .func, index := 0 }]
  code := [{ locals := [], body := itBcode c a b }]

/-- The `name` section of the `if` model. -/
def itMetadata : Target.Metadata where
  names := { functions := [(0, "f_0")], locals := [(0, [(0, "x_0"), (1, "x_1")])],
             types := [(0, "t_0")] }

/-- **The resolved output** of the `if` model. -/
def itOutput (c a b : BTree) : Target.Output where
  payload := itPayload c a b
  metadata := itMetadata

end Silmaril.Wasm.Wax.Full.Decompile.Param
