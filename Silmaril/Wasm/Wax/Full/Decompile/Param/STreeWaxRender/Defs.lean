module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWax.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.OpTreeModule.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt

/-- A bare value block or value `if`, which may start a statement without parentheses. -/
def STree.isBlockLike : STree → Bool
  | .blk _ | .ite .. => true
  | _ => false

/-- A binary expression with a block-shaped leftmost operand, ignoring precedence parentheses. -/
def STree.startsWithBlock : STree → Bool
  | .bin _ a _ => a.isBlockLike || a.startsWithBlock
  | _ => false

/-- Wrap the text in parentheses when its precedence or statement position requires them. -/
def stParen (needed : Bool) (cs : List Char) : List Char :=
  if needed then '(' :: (cs ++ [')']) else cs

/-- A braced singleton body. The inner text includes any statement parentheses. -/
def stBraced (n : Nat) (cs : List Char) : List Char :=
  "{\n".toList ++ bIndent (n + 1) ++ cs ++ ";\n".toList ++ bIndent n ++ ['}']

/-- The exact Wax expression spelling at indentation `n` and required precedence `p`. -/
def STree.text (n p : Nat) : STree → List Char
  | .local k => (Convert.localName k.val).toList
  | .bin o a b => stParen (binLvl o < p) <|
      if isRot o then
        a.text n 13 ++ '.' :: (rotName o).toList ++ '(' :: b.text n 2 ++ [')']
      else
        a.text n (binLvl o) ++ ' ' :: (binSpell o).toList ++ ' ' :: b.text n (binLvl o + 1)
  | .blk e => "do i32 ".toList ++ stBraced n (stParen e.startsWithBlock (e.text (n + 1) 1))
  | .ite c a b =>
      "if ".toList ++ c.text n 2 ++ " => i32 ".toList ++
        stBraced n (stParen a.startsWithBlock (a.text (n + 1) 1)) ++ " else ".toList ++
        stBraced n (stParen b.startsWithBlock (b.text (n + 1) 1))

/-- The statement text without indentation or its final semicolon. -/
def STree.stmtText (e : STree) (n : Nat) : List Char :=
  stParen e.startsWithBlock (e.text n 1)

/-- The full two-parameter `run` module text. -/
def stModuleText (e : STree) : String :=
  String.ofList ((modPrefix .i32).toList ++ e.stmtText 1 ++ ";\n}\n".toList)

end Silmaril.Wasm.Wax.Full.Decompile.Param
