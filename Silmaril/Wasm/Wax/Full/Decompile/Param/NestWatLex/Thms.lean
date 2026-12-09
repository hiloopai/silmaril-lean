module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.NestWatLines.Thms
public import Silmaril.Formats.SExp.WatRender.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamNestWatLex

/-! # A printed nested body, read by the production lexer and bracketer

`NestWatLines` gives the lines Wax's native printer emits for a nested body (`NestList`) and a
token model `ts` for them. This header proves that model is what production reads from the text:

* **Lexing** (`lex_renderInstrs_nest`). The production lexer `lexGo .core3` reads the rendered
  body `s` as `elemToks ts`, followed by its reading of whatever text `R` comes next. The
  hypotheses are `NestList`'s own: flat instructions are `FlatAt` (plain words, fitting the
  margin), a block head fits the margin. `R` is anything the lexer reads with enough fuel; the
  body ends in a newline, so nothing in `R` can join its last word.
* **Bracketing** (`trees_nest`). The bracketer `treesGo` turns `elemToks ts` back into the trees
  `ts`, followed by its result on whatever tokens come next. Each block's `(result T)` becomes
  one list tree.

Lines are three shapes: a flat line of plain words, `block (result T)`, and `end`. Each lexes as a
well-formed run of words, spaces, parentheses and one newline.

This is about a body's text only. It makes no claim about the module text around it (header,
locals, closing parenthesis), the pre-layout passes, bytes, or text that is not a `NestList`
rendering. Its suffix hypotheses (`hR`) are left to the caller.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat
open Silmaril.Formats.SExpEncoding.Wat.Render

/-- **Lexing a printed nested body.** -/
theorem lex_renderInstrs_nest {words : Target.TInstr → List String} {d : Nat}
    {is : List Target.TInstr} {ls : List Wat.Line} {ts : List SExp}
    (h : NestList words d is ls ts) {s : String} (hs : Wat.renderInstrs is d = .ok s)
    (R : Chars) (us : List Tok) (M : Nat) (hR : ∀ m ≥ M, lexGo .core3 m R = some us) :
    ∀ m ≥ M + s.length, lexGo .core3 m (s.toList ++ R) = some (elemToks ts ++ us) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NestWatLex.lex_renderInstrs_nest h hs R us M hR

/-- **Bracketing a nested body's tokens.** -/
theorem trees_nest {words : Target.TInstr → List String} {d : Nat}
    {is : List Target.TInstr} {ls : List Wat.Line} {ts : List SExp}
    (h : NestList words d is ls ts) (R : List Tok) (zs : List SExp) (out : List Tok) (M : Nat)
    (hR : ∀ m ≥ M, treesGo m R = some (zs, out)) :
    ∀ m ≥ M + (elemToks ts).length, treesGo m (elemToks ts ++ R) = some (ts ++ zs, out) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NestWatLex.trees_nest h R zs out M hR

/-- **The representative**: the body Wax prints for `x_0 + do i32 { x_1 * x_0 }` lexes as its
tokens. -/
theorem lex_renderInstrs_rep {s : String} (hs : Wat.renderInstrs nestRepBody 1 = .ok s)
    (R : Chars) (us : List Tok) (M : Nat) (hR : ∀ m ≥ M, lexGo .core3 m R = some us) :
    ∀ m ≥ M + s.length, lexGo .core3 m (s.toList ++ R) = some (elemToks nestRepToks ++ us) :=
  lex_renderInstrs_nest nestList_rep hs R us M hR

/-- **The representative**: its tokens bracket back to its token trees. -/
theorem trees_rep (R : List Tok) (zs : List SExp) (out : List Tok) (M : Nat)
    (hR : ∀ m ≥ M, treesGo m R = some (zs, out)) :
    ∀ m ≥ M + (elemToks nestRepToks).length,
      treesGo m (elemToks nestRepToks ++ R) = some (nestRepToks ++ zs, out) :=
  trees_nest nestList_rep R zs out M hR

end Silmaril.Wasm.Wax.Full.Decompile.Param
