module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NestWatLines.Defs

@[expose] public section

/-! # A result-valued `if` in Wax's native WAT printer

Wax's printer `Wat.instrLines d` lays out an unlabelled `if` with a value block type as follows:
* the filled head `if (result T)` at depth `d`;
* the then-branch's lines at depth `d + 1`;
* when the else-branch is non-empty, `else` at depth `d` and its lines at depth `d + 1`;
* `end` at depth `d`.

`IteAt words d i ls ts` describes one such `if` whose two branches are `NestList` bodies
(#9457): flat instructions and value blocks, nested to any depth, but no `if`. `ls` is its lines
and `ts` its WAT tokens. The two syntactic forms are separate constructors:
* `withElse`: a non-empty else-branch. The tokens are `if`, `(result T)`, the then-branch's
  tokens, `else`, the else-branch's tokens, `end`.
* `noElse`: an empty else-branch, printed with no `else`. The tokens are `if`, `(result T)`, the
  then-branch's tokens, `end`.

In both, the head line must fit the margin at its indentation (`hw`). The relation fixes lines and
tokens only; `IteWatLines.Thms` proves the printer, lexer and bracketer agree with it.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Formats.SExpEncoding

/-- The unlabelled `if` with result type `t`. -/
abbrev valIf (t : Silmaril.Wasm.IntType) (th el : List Target.TInstr) : Target.TInstr :=
  .if none (some (.valType (tval t))) th el

/-- The head line of a value `if`. -/
def ifText : Silmaril.Wasm.IntType → String
  | .i32 => "if (result i32)"
  | .i64 => "if (result i64)"

/-- One value `if` over two nested bodies, with its lines and tokens. -/
inductive IteAt (words : Target.TInstr → List String) :
    Nat → Target.TInstr → List Wat.Line → List SExp → Prop
  | withElse {d : Nat} (t : Silmaril.Wasm.IntType) {th el : List Target.TInstr}
      {lt le : List Wat.Line} {tt te : List SExp} (hw : 2 * d + 15 ≤ Wat.margin)
      (hth : NestList words (d + 1) th lt tt) (hel : NestList words (d + 1) el le te)
      (hne : el ≠ []) :
      IteAt words d (valIf t th el)
        (⟨d, ifText t⟩ :: (lt ++ (⟨d, "else"⟩ :: le) ++ [⟨d, "end"⟩]))
        (.atom (.sym "if") :: listOf [.atom (.sym "result"), .atom (.sym (typeWord t))] ::
          (tt ++ .atom (.sym "else") :: (te ++ [.atom (.sym "end")])))
  | noElse {d : Nat} (t : Silmaril.Wasm.IntType) {th : List Target.TInstr}
      {lt : List Wat.Line} {tt : List SExp} (hw : 2 * d + 15 ≤ Wat.margin)
      (hth : NestList words (d + 1) th lt tt) :
      IteAt words d (valIf t th [])
        (⟨d, ifText t⟩ :: (lt ++ [⟨d, "end"⟩]))
        (.atom (.sym "if") :: listOf [.atom (.sym "result"), .atom (.sym (typeWord t))] ::
          (tt ++ [.atom (.sym "end")]))

/-- The representative: the `if` Wax prints for `if x_0 => i32 { do i32 { x_1 } } else { x_0 }`,
with a value block over `local.get $x_1` in its then-branch and `local.get $x_0` in its
else-branch. -/
def iteRepIf : Target.TInstr :=
  valIf .i32 [valBlock .i32 ((OpTree.param 1).tcode .i32)] ((OpTree.param 0).tcode .i32)

end Silmaril.Wasm.Wax.Full.Decompile.Param
