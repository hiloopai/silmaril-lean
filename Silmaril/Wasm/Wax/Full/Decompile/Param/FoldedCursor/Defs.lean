module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSource

/-! # Folded trees of one-instruction operations

`FTree` is the folded WAT spelling of a tree of one-instruction operations:
```
(name imm… operand…)
```
Here `name imm…` is one plain instruction, and each operand is again an `FTree`.
* `FTree.sexp` is its S-expression.
* `FTree.code` is the postorder instruction sequence: the operands' code from left to right,
  then the node's own instruction.
* `FTree.need` is the parser fuel the cursor lemma asks for.

`FTree.Reads I t` is the per-node cursor hypothesis about production `Source.plain?`, and it
must hold at every node:
* **Head.** The head is not one of the structured keywords `block`, `loop`, `try_table`, `if`,
  which `foldedFuel?` dispatches separately.
* **Token boundary.** On the node's items, `plain?` returns exactly the node's instruction. Its
  unconsumed rest is exactly the operands' S-expressions, so the immediates end where the
  operands begin.

Nothing here is a claim about arbitrary folded WAT.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Formats.SExpEncoding
open Silmaril.Wasm.Text.Core

/-- A folded tree: a plain instruction `name imm…` (as `ins`) applied to folded operands. -/
inductive FTree where
  | node (name : String) (imms : List SExp) (ins : Instr) (kids : List FTree)

mutual
/-- The folded S-expression `(name imm… operand…)`. -/
def FTree.sexp : FTree → SExp
  | .node name imms _ kids => listOf (.atom (.sym name) :: (imms ++ FTree.sexps kids))

/-- The S-expressions of a sequence of folded trees. -/
def FTree.sexps : List FTree → List SExp
  | [] => []
  | t :: ts => t.sexp :: FTree.sexps ts
end

mutual
/-- Postorder code: the operands' code, then the node's instruction. -/
def FTree.code : FTree → List Instr
  | .node _ _ ins kids => FTree.codes kids ++ [ins]

/-- The code of a sequence of folded trees, in order. -/
def FTree.codes : List FTree → List Instr
  | [] => []
  | t :: ts => t.code ++ FTree.codes ts
end

mutual
/-- Fuel `foldedFuel?` needs on a tree. -/
def FTree.need : FTree → Nat
  | .node _ _ _ kids => FTree.needs kids + 1

/-- Fuel `exprFuel?` needs on a sequence of trees. -/
def FTree.needs : List FTree → Nat
  | [] => 1
  | t :: ts => max t.need (FTree.needs ts) + 1
end

/-- The heads `foldedFuel?` dispatches to its structured branches. -/
def structuredHead (name : String) : Bool :=
  name == "block" || name == "loop" || name == "try_table" || name == "if"

mutual
/-- The per-node cursor hypothesis: an unstructured head, and `plain?` reads exactly the
node's instruction, leaving exactly the operands. -/
def FTree.Reads (I : IdCtx) : FTree → Prop
  | .node name imms ins kids =>
    structuredHead name = false ∧
      ((Source.plain? I (.atom (.sym name) :: (imms ++ FTree.sexps kids))).map
        fun p => (p.instruction, p.rest)) = some (ins, FTree.sexps kids) ∧
      FTree.ReadsAll I kids

/-- `FTree.Reads` at every tree of a sequence. -/
def FTree.ReadsAll (I : IdCtx) : List FTree → Prop
  | [] => True
  | t :: ts => FTree.Reads I t ∧ FTree.ReadsAll I ts
end

/-! ## Fixtures -/

/-- Locals `$x_0`, `$x_1` and functions `$f_0`, `$f_1`. -/
def foldedCtx : IdCtx :=
  { locals := [some "x_0", some "x_1"], funcs := [some "f_0", some "f_1"] }

/-- `(local.get $x_k)`. -/
def foldedGet (k : Fin 2) : FTree :=
  .node "local.get" [.atom (.id (if k.val = 0 then "x_0" else "x_1"))]
    (.localGet ⟨⟨k.val, by omega⟩⟩) []

/-- `(i32.const spelling)`. -/
def foldedConst (spelling : String) (b : BitVec 32) : FTree :=
  .node "i32.const" [.atom (.sym spelling)] (.intConst .i32 b) []

/-- Nested: `(i32.add (local.get $x_0) (i32.mul (i32.const 7) (local.get $x_1)))`. -/
def foldedNested : FTree :=
  .node "i32.add" [] (.intBinOp .i32 .add)
    [foldedGet 0, .node "i32.mul" [] (.intBinOp .i32 .mul) [foldedConst "7" 7, foldedGet 1]]

/-- A call inside an operator:
`(i32.sub (call $f_1 (local.get $x_0) (i32.const -3)) (local.get $x_1))`. -/
def foldedCall : FTree :=
  .node "i32.sub" [] (.intBinOp .i32 .sub)
    [.node "call" [.atom (.id "f_1")] (.call ⟨⟨1, by decide⟩⟩)
      [foldedGet 0, foldedConst "-3" (-3)], foldedGet 1]

end Silmaril.Wasm.Wax.Full.Decompile.Param
