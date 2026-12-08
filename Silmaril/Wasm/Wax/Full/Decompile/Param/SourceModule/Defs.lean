module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GStmtFnRoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GenCallParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CExprText.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeStmt.Defs

/-! # The function-body statements with a proved source round trip

`SupportedStmt s` says that the body statement `s` belongs to one of the statement families whose
render, lexer and parser facts (`FnBodyRoundTrip.StmtRT`) are proved:
* `bStmt t e`: a `BTree` expression statement (blocks and rotations);
* `iStmt c a b`: the result-valued `if` over `BTree` parts;
* `gStmt t g`: a generated statement (flat call, `let`, assignment, `return`, operator tree);
* `cStmt g`: a nested generated call;
* `eStmt e`: an expression composing operators and calls;
* `ctStmt t c`: a constant tree, with integer literal leaves of every bit pattern.

`SupportedFn p` says that a field and its text are a function field with a supported body:
* any export attribute or none;
* a function name `f` with `IdentOk f ':'` and a type use `tn` with `IdentOk tn '('`;
* the header `(x_0: T, x_1: T) -> T`;
* a non-empty body of supported statements.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.SourceModule

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip
open Silmaril.Wasm.Wax.Full.Decompile.Param.FnBodyRoundTrip

/-- A body statement from one of the proved statement families. -/
def SupportedStmt (s : BodyStmt) : Prop :=
  (∃ t e, s = bStmt t e) ∨ (∃ c a b, s = iStmt c a b) ∨
    (∃ t g, s = GStmtFnRoundTrip.gStmt t g) ∨ (∃ g, s = GenCallParse.cStmt g) ∨
    (∃ e, s = CExprParse.eStmt e) ∨ (∃ t c, s = CTreeStmt.ctStmt t c)

/-- A function field, with its rendered text, whose body is supported. -/
def SupportedFn (p : FieldSeg × String) : Prop :=
  ∃ exp f tn t s ss, IdentOk f ':' = true ∧ IdentOk tn '(' = true ∧
    (∀ x ∈ s :: ss, SupportedStmt x) ∧ p = (fnSeg exp f tn t s ss, fnText exp f tn t s ss)

end Silmaril.Wasm.Wax.Full.Decompile.Param.SourceModule
