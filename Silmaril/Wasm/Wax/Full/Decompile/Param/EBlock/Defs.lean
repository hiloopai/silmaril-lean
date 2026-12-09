module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ETrees.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeModuleParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BinOp.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.OpTree.Defs

@[expose] public section

/-! # A bounded `ETree` subprofile with blocks in operand position

`BTree` is the part of `ETree` (`ETrees.Defs`) at one integer type `t`. Its trees are built from:
* the parameters `x_0` and `x_1`;
* integer binary operators;
* value-typed blocks `do T { e; }`, used as operands.

`BTree.toE t` embeds it, and `bMod t e` is the one-function `ETree` module `run : (t, t) → t`
whose body is `e`.

**Text.** `BTree.text t n p e` is the text production prints for `e` at precedence `p` and
indentation `n`. A rotation prints as the method call `a.rotl(b)` / `a.rotr(b)`, with its receiver
at the postfix level and its argument at the assignment level, as `LTree`'s text does. A block prints its body as an indented statement on its own line, and
`BTree.stmtText` parenthesizes a statement that starts with a block, as `Render.stmts` does.
`BTree.kinds t p e` is the token kinds of that text. Kinds do not depend on the indentation.

**Bounds.** The source theorem's one remaining bound is `BTree.NoRot`, which is decidable:
there are no rotations. Rotations print as method calls (`a.rotl(b)`), which `BTree.text` does not
cover.

`BTree.Ok` is the first, more restricted bound, kept for the original statements. It is
`NoRot` and also requires that no operator's right operand has a block as its leftmost atom
(`lead`). Those statements also require a function body that is not a bare block
(`BTree.isBlk`). Both extra conditions came from cursor gaps that the parser lane has since closed
(#9432, #9433).
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt

/-- Integer trees over the two parameters, with value-typed blocks. -/
inductive BTree where
  | local (k : Fin 2)
  | bin (o : Silmaril.Wasm.IntBinOp) (a b : BTree)
  | blk (e : BTree)

/-- The `ETree` of a tree at integer type `t`. -/
def BTree.toE (t : Silmaril.Wasm.IntType) : BTree → ETree
  | .local k => .local k.val
  | .bin o a b => .bin t o (a.toE t) (b.toE t)
  | .blk e => .block (.int t) (e.toE t)

/-- The one-function module `run : (t, t) → t` with body `e`. -/
def bMod (t : Silmaril.Wasm.IntType) (e : BTree) : Silmaril.Wasm.Module :=
  etreesMod [("run", (([.int t, .int t], .int t), e.toE t))]

/-- The expected AST of `bMod t e`. -/
def bAst (t : Silmaril.Wasm.IntType) (e : BTree) : Module Loc :=
  etreesAst [("run", (([.int t, .int t], .int t), e.toE t))]

/-- The Wax expression of a tree. -/
def BTree.wax (t : Silmaril.Wasm.IntType) : BTree → Instr Loc
  | .local k => Convert.mk (.get (Convert.ident (Convert.localName k.val)))
  | .bin o a b => binBody o (a.wax t) (b.wax t)
  | .blk e => Convert.mk (.block none ⟨[], [Convert.numType (.int t)]⟩ (Convert.L [e.wax t]))

/-- A bare block. -/
def BTree.isBlk : BTree → Bool
  | .blk _ => true
  | _ => false

/-- The leftmost operand is a block, ignoring parentheses (`Render.startsWithBlock`). -/
def BTree.swb : BTree → Bool
  | .bin _ a _ => a.isBlk || a.swb
  | _ => false

/-- The leftmost atom is a block (structurally: through left operands, whatever the
parentheses). -/
def BTree.lead : BTree → Bool
  | .local _ => false
  | .blk _ => true
  | .bin _ a _ => a.lead

/-- **The bounds**: no rotations, and no right operand's leftmost atom is a block. -/
def BTree.Ok : BTree → Bool
  | .local _ => true
  | .bin o a b => !isRot o && !b.lead && a.Ok && b.Ok
  | .blk e => e.Ok

/-- **The remaining bound**: no rotations. `Ok` implies it. -/
def BTree.NoRot : BTree → Bool
  | .local _ => true
  | .bin o a b => !isRot o && a.NoRot && b.NoRot
  | .blk e => e.NoRot

/-- The number of nodes, leaves and blocks. -/
def BTree.size : BTree → Nat
  | .local _ => 1
  | .bin _ a b => a.size + b.size + 1
  | .blk e => e.size + 1

/-- Four spaces per indentation level. -/
def bIndent (n : Nat) : List Char := List.replicate (4 * n) ' '

/-- The printed text at type `t`, indentation `n` and precedence `p`. A block's body is its
statement, on its own line at indentation `n + 1`. -/
def BTree.text (t : Silmaril.Wasm.IntType) (n : Nat) : Nat → BTree → List Char
  | _, .local k => (Convert.localName k.val).toList
  | p, .bin o a b =>
    let body := if isRot o then
        a.text t n 13 ++ '.' :: (rotName o).toList ++ '(' :: b.text t n 2 ++ [')']
      else a.text t n (binLvl o) ++ ' ' :: (binSpell o).toList ++ ' ' :: b.text t n (binLvl o + 1)
    if binLvl o < p then '(' :: (body ++ [')']) else body
  | _, .blk e =>
    "do ".toList ++ (tyName t).toList ++ " {\n".toList ++ bIndent (n + 1) ++
      (if e.swb then '(' :: (e.text t (n + 1) 1 ++ [')']) else e.text t (n + 1) 1) ++
      ";\n".toList ++ bIndent n ++ ['}']

/-- The text of a tree as a statement, without its `;`. -/
def BTree.stmtText (t : Silmaril.Wasm.IntType) (n : Nat) (e : BTree) : List Char :=
  if e.swb then '(' :: (e.text t n 1 ++ [')']) else e.text t n 1

/-- Token kinds of the text at precedence `p`. -/
def BTree.kinds (t : Silmaril.Wasm.IntType) : Nat → BTree → List Token
  | _, .local k => [.ident (Convert.localName k.val)]
  | p, .bin o a b =>
    let body := if isRot o then
        a.kinds t 13 ++ [.dot, .ident (rotName o), .lparen] ++ b.kinds t 2 ++ [.rparen]
      else a.kinds t (binLvl o) ++ binTok o :: b.kinds t (binLvl o + 1)
    if binLvl o < p then .lparen :: (body ++ [.rparen]) else body
  | _, .blk e =>
    [.do_, .ident (tyName t), .lbrace] ++
      (if e.swb then .lparen :: (e.kinds t 0 ++ [.rparen]) else e.kinds t 0) ++ [.semi, .rbrace]

/-- Token kinds of a statement, without its `;`. -/
def BTree.stmtKinds (t : Silmaril.Wasm.IntType) (e : BTree) : List Token :=
  if e.swb then .lparen :: (e.kinds t 0 ++ [.rparen]) else e.kinds t 0

end Silmaril.Wasm.Wax.Full.Decompile.Param
