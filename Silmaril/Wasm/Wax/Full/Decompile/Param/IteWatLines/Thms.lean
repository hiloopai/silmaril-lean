module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteWatLines.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteWatParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.NestWatLex.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamIteWatLines

/-! # A result-valued `if` in Wax's native WAT printer: lines, lexing and the reader's premises

This is the printer side of #9492's reader step, for one value `if` whose branches are nested
bodies (`IteAt`, over #9457's `NestList`). Both `else` forms are separate syntactic
constructors, `withElse` and `noElse`.

* **Lines** (`instrLines_iteAt`, `renderInstrs_iteAt`). Production `Wat.instrLines` returns
  exactly the relation's lines, for both forms. The head `if (result T)` stays on one line under
  the margin condition `2 * d + 15 ≤ Wat.margin`. The branches' own margin conditions are their
  `NestList`s'.
* **Lexing and bracketing** (`lex_renderInstrs_iteAt`, `trees_iteAt`). The production lexer
  `lexGo .core3` reads the rendered text as `elemToks ts`, followed by its reading of the next
  text. `treesGo` brackets the tokens back to `ts`, with `(result T)` as one list tree. The new
  line shapes are `if (result T)` and the single word `else`; the rest is #9461's.
* **The reader's branch premises** (`exprFuel_nestIfElse`, `exprFuel_nestIfNoElse`). A
  `NestList` branch's tokens are `Balanced`, so they contain no `else`. They start with an atom
  and never with an `$id`. So #9492's `exprFuel_ifElse` / `exprFuel_ifNoElse` apply, needing
  only the branch reads and the suffix condition on `rest`.
* **The representative** (`iteAt_rep`). The `if` that production `compileWat` prints for
  `if x_0 => i32 { do i32 { x_1 } } else { x_0 }` is an `IteAt` at depth `1`.

Not claimed: an `if` inside a branch or a block (recursive nesting needs a wider relation and a
wider reader `Balanced`), pre-layout facts for `if`, module composition, family instances, or
validation of the `noElse` form.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat
open Silmaril.Formats.SExpEncoding.Wat.Render
open Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Text.Core

/-- **Lines**, for both `else` forms. -/
theorem instrLines_iteAt {words : Target.TInstr → List String} {d : Nat} {i : Target.TInstr}
    {ls : List Wat.Line} {ts : List SExp} (h : IteAt words d i ls ts) :
    Wat.instrLines d i = .ok ls :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IteWatLines.instrLines_iteAt h

/-- **Text**: each line rendered and ended by a newline. -/
theorem renderInstrs_iteAt {words : Target.TInstr → List String} {d : Nat} {i : Target.TInstr}
    {ls : List Wat.Line} {ts : List SExp} (h : IteAt words d i ls ts) :
    Wat.renderInstrs [i] d = .ok (String.join (ls.map fun l => l.render ++ "\n")) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IteWatLines.renderInstrs_iteAt h

/-- **Lexing** the printed `if`. -/
theorem lex_renderInstrs_iteAt {words : Target.TInstr → List String} {d : Nat}
    {i : Target.TInstr} {ls : List Wat.Line} {ts : List SExp} (h : IteAt words d i ls ts)
    {s : String} (hs : Wat.renderInstrs [i] d = .ok s) (R : Chars) (us : List Tok) (M : Nat)
    (hR : ∀ m ≥ M, lexGo .core3 m R = some us) :
    ∀ m ≥ M + s.length, lexGo .core3 m (s.toList ++ R) = some (elemToks ts ++ us) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IteWatLines.lex_renderInstrs_iteAt h hs R us M hR

/-- **Bracketing** the `if`'s tokens. -/
theorem trees_iteAt {words : Target.TInstr → List String} {d : Nat} {i : Target.TInstr}
    {ls : List Wat.Line} {ts : List SExp} (h : IteAt words d i ls ts)
    (R : List Tok) (zs : List SExp) (out : List Tok) (M : Nat)
    (hR : ∀ m ≥ M, treesGo m R = some (zs, out)) :
    ∀ m ≥ M + (elemToks ts).length, treesGo m (elemToks ts ++ R) = some (ts ++ zs, out) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IteWatLines.trees_iteAt h R zs out M hR

/-- **The reader on a printed `if … else … end`**, from nested branches. -/
theorem exprFuel_nestIfElse {words : Target.TInstr → List String} {d : Nat}
    {th el : List Target.TInstr} {lt le : List Wat.Line} {tt te : List SExp}
    (hth : NestList words (d + 1) th lt tt) (hel : NestList words (d + 1) el le te)
    (I : IdCtx) (t : Silmaril.Wasm.IntType) (ca cb : List Silmaril.Wasm.Instr)
    (rest : List SExp) (f : Nat) (hrest : ∀ n tail, rest ≠ .atom (.id n) :: tail)
    (hca : (Source.exprFuel? f { I with labels := none :: I.labels } tt).map Subtype.val =
      some ca)
    (hcb : (Source.exprFuel? f { I with labels := none :: I.labels } te).map Subtype.val =
      some cb) :
    (Source.exprFuel? (f + 2) I
      (.atom (.sym "if") :: listOf [.atom (.sym "result"), .atom (.sym (typeWord t))] ::
        (tt ++ .atom (.sym "else") :: (te ++ [.atom (.sym "end")])) ++ rest)).map Subtype.val =
      (Source.exprFuel? (f + 1) I rest).map
        fun r => .if_ (.value (.num (.int t))) ca cb :: r.1 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IteWatLines.exprFuel_nestIfElse hth hel I t ca cb rest f
    hrest hca hcb

/-- **The reader on a printed `if … end`** (no `else`), from a nested then-branch. -/
theorem exprFuel_nestIfNoElse {words : Target.TInstr → List String} {d : Nat}
    {th : List Target.TInstr} {lt : List Wat.Line} {tt : List SExp}
    (hth : NestList words (d + 1) th lt tt)
    (I : IdCtx) (t : Silmaril.Wasm.IntType) (ca : List Silmaril.Wasm.Instr)
    (rest : List SExp) (f : Nat) (hrest : ∀ n tail, rest ≠ .atom (.id n) :: tail)
    (hca : (Source.exprFuel? f { I with labels := none :: I.labels } tt).map Subtype.val =
      some ca) :
    (Source.exprFuel? (f + 2) I
      (.atom (.sym "if") :: listOf [.atom (.sym "result"), .atom (.sym (typeWord t))] ::
        (tt ++ [.atom (.sym "end")]) ++ rest)).map Subtype.val =
      (Source.exprFuel? (f + 1) I rest).map
        fun r => .if_ (.value (.num (.int t))) ca [] :: r.1 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IteWatLines.exprFuel_nestIfNoElse hth I t ca rest f hrest
    hca

/-- **The representative** is an `IteAt` at depth `1`. -/
theorem iteAt_rep : ∃ ls ts, IteAt straightWords 1 iteRepIf ls ts :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IteWatLines.iteAt_rep

end Silmaril.Wasm.Wax.Full.Decompile.Param
