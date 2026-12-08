module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ExportGlobalRoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.StmtBlockParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeModuleParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.EBlock.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteTopModel.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteSourceLex.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.StmtRun.Defs

/-! # Function fields with a statement-list body, as round-trip fields

A **body statement** (`BodyStmt`) is an instruction `wax` with its rendered text (at indentation
`1`, parenthesized as `Render.stmts` prints it, without the `;`), its token kinds and the parser
fuel its cursor needs. `StmtRT` is its round-trip contract:
* production `Render.stmts 1 [wax]` prints `    text;\n`;
* the text is a `StmtLex` statement (`LexInt.StmtRun`): it starts with a non-space scalar, is
  ASCII, and is read as `kinds` whenever it is followed by `;`;
* the fuel is a genuine size bound, at most `64` per token of `kinds ++ [;]`;
* `StmtCursor`: at every statement fuel `n ≥ fuel`, the window `kinds ++ [;]` extends any
  following `BlkSeq` by one statement relocating to `wax`.

The function field is
```
#[export = "name"]          -- only when exported
fn f: tn(x_0: T, x_1: T) -> T {
    s₁;
    …
    sₖ;
}
```
for an integer type `T`, any non-empty list of body statements, a function name `f` and a type
use `tn`.

The two statement families provided here are the `BTree` expression statements (`bStmt t e`,
every tree: blocks and rotations included) and the result-valued `if` over `BTree` parts
(`iStmt c a b`).
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse

/-- One body statement: its instruction, rendered text, token kinds and cursor fuel. -/
structure BodyStmt where
  wax : Instr Loc
  text : List Char
  kinds : List Token
  fuel : Nat

/-- The statement as a lexer statement. -/
def BodyStmt.lex (s : BodyStmt) : LexStmt := ⟨s.text, s.kinds⟩

/-- **The statement cursor.** At every statement fuel `n ≥ s.fuel`, the window `kinds ++ [;]`
followed by any `BlkSeq` is a `BlkSeq` with one more statement, relocating to `s.wax`. -/
def StmtCursor (s : BodyStmt) : Prop :=
  ∀ (ts : Array LToken) (n j k : Nat) (r : List Token) (es : List (Instr Loc)) (bs : List Bool),
    s.fuel ≤ n → (KL ts).drop j = s.kinds ++ .semi :: r →
    StmtBlockParse.BlkSeq ts n (j + s.kinds.length + 1) es bs k →
    ∃ y b, StmtBlockParse.BlkSeq ts n j (y :: es) (b :: bs) k ∧ relocInstr Loc.dummy y = s.wax

/-- **The round-trip contract of one body statement.** -/
def StmtRT (s : BodyStmt) : Prop :=
  Render.stmts 1 [s.wax] = .ok ("    " ++ String.ofList s.text ++ ";\n") ∧ StmtLex s.lex ∧
    s.fuel ≤ 64 * (s.kinds.length + 1) ∧ StmtCursor s

/-- The body text after the first indentation, before the last `;`. -/
def fbLit (s : BodyStmt) (ss : List BodyStmt) : List Char :=
  stmtsLit s.lex (ss.map BodyStmt.lex)

/-- The body's token kinds, every statement with its `;`. -/
def fbKinds (s : BodyStmt) (ss : List BodyStmt) : List Token :=
  stmtsKinds s.lex (ss.map BodyStmt.lex) ++ [.semi]

/-- The body's total cursor fuel. -/
def fbFuel (s : BodyStmt) (ss : List BodyStmt) : Nat :=
  ((s :: ss).map BodyStmt.fuel).sum

/-- The body's instructions. -/
def fbWax (s : BodyStmt) (ss : List BodyStmt) : List (Instr Loc) :=
  (s :: ss).map BodyStmt.wax

/-- The export attribute's line, if any. -/
def expText : Option String → String
  | some name => ExportGlobalRoundTrip.exportText name
  | none => ""

/-- The export attribute's tokens, if any. -/
def expToks : Option String → List Token
  | some name => ExportGlobalParse.exportToks name
  | none => []

/-- The export attribute, if any. -/
def expAttrs : Option String → List Attribute
  | some name => [Convert.stringAttr "export" name]
  | none => []

/-- The rendered function field. -/
def fnText (exp : Option String) (f tn : String) (t : IntType) (s : BodyStmt)
    (ss : List BodyStmt) : String :=
  expText exp ++ "fn " ++ f ++ ": " ++ tn ++ "(x_0: " ++ tyName t ++ ", x_1: " ++ tyName t ++
    ") -> " ++ tyName t ++ " {\n    " ++ String.ofList (fbLit s ss) ++ ";\n}\n"

/-- The header's tokens after `fn`, through `{`. -/
def fnHeadToks (f tn : String) (t : IntType) : List Token :=
  [.ident f, .colon, .ident tn, .lparen, .ident "x_0", .colon, .ident (tyName t), .comma,
    .ident "x_1", .colon, .ident (tyName t), .rparen, .arrow, .ident (tyName t), .lbrace]

/-- The function field's token kinds. -/
def fnToks (exp : Option String) (f tn : String) (t : IntType) (s : BodyStmt)
    (ss : List BodyStmt) : List Token :=
  expToks exp ++ .fn :: fnHeadToks f tn t ++ fbKinds s ss ++ [.rbrace]

/-- The function field, at `Loc.dummy`. -/
def fnTarget (exp : Option String) (f tn : String) (t : IntType) (ws : List (Instr Loc)) :
    Located (ModuleField Loc) :=
  Convert.L (.func (Convert.ident f) (some (Convert.ident tn))
    (some ⟨[Convert.L (some (Convert.ident "x_0"), Convert.numType (.int t)),
      Convert.L (some (Convert.ident "x_1"), Convert.numType (.int t))],
      [Convert.numType (.int t)]⟩) (none, ws) (expAttrs exp))

/-- The function field as a field segment. -/
def fnSeg (exp : Option String) (f tn : String) (t : IntType) (s : BodyStmt)
    (ss : List BodyStmt) : FieldSeg :=
  ⟨fnToks exp f tn t s ss, fbFuel s ss + 5, fnTarget exp f tn t (fbWax s ss)⟩

/-! ## Two statement families -/

/-- A `BTree` expression statement, at integer type `t`. -/
def bStmt (t : IntType) (e : BTree) : BodyStmt :=
  ⟨e.wax t, e.stmtText t 1, e.stmtKinds t, 64 * e.size + 20⟩

/-- The result-valued `if C => i32 { A; } else { B; }` over `BTree` parts. -/
def iStmt (c a b : BTree) : BodyStmt :=
  ⟨iWax c a b, iStmtText c a b, iStmtKinds c a b, 64 * (c.size + a.size + b.size) + 23⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip
