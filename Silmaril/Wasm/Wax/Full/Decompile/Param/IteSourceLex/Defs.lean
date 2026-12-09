module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteTopModel.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.StmtRun.Defs

@[expose] public section

/-! # The text and token kinds of the shared `if` model's source

Production `Render.render (iAst c a b)` prints the module prefix, then one body statement and its
`;`:
```
    if C => i32 {
        A;
    } else {
        B;
    };
```
* `C` is the condition `c.text .i32 1 2`, at `Render.pAssign = 2`. It has no statement-level
  parentheses, even when it starts with a block.
* `A` and `B` are the branches as statements, `a.stmtText .i32 2` and `b.stmtText .i32 2`. These
  are parenthesized when they start with a block.

`iStmtText c a b` is that statement without its `;`, and `iStmtKinds c a b` is its token kinds.
These kinds are the boundary between the render/lex slice (`IteSourceLex.Thms`) and the parser.
The lexer reads the module as `boundModKinds .i32 (iStmtKinds c a b ++ [.semi])`.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt

/-- The body statement's text, without its `;`. -/
def iStmtText (c a b : BTree) : List Char :=
  "if ".toList ++ c.text .i32 1 2 ++ " => ".toList ++ (tyName .i32).toList ++ " {\n".toList ++
    bIndent 2 ++ a.stmtText .i32 2 ++ ";\n".toList ++ bIndent 1 ++ "} else {\n".toList ++
    bIndent 2 ++ b.stmtText .i32 2 ++ ";\n".toList ++ bIndent 1 ++ ['}']

/-- The body statement's token kinds, without its `;`. -/
def iStmtKinds (c a b : BTree) : List Token :=
  [.if_] ++ c.kinds .i32 2 ++ [.fatarrow, .ident (tyName .i32), .lbrace] ++ a.stmtKinds .i32 ++
    [.semi, .rbrace, .else_, .lbrace] ++ b.stmtKinds .i32 ++ [.semi, .rbrace]

/-- The rendered module text. -/
def iModText (c a b : BTree) : String :=
  String.ofList ((modPrefix .i32).toList ++ iStmtText c a b ++ ";\n}\n".toList)

end Silmaril.Wasm.Wax.Full.Decompile.Param
