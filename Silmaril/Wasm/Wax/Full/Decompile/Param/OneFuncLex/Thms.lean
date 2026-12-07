module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncLex.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncText.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeWaxLex.Defs
public import Silmaril.Formats.SExp.EncodingWatFullLexer
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOneFuncLex

/-! # The native module text, lexed and bracketed by the production reader

**The header lexer prefix property** (`lex_headerText`), for both integer types. If the
production lexer reads some rest `R` as `ts`, then it reads `headerText t` followed by `R` as
`headerToks t ++ ts`. The header is `OpTreeWaxLex`'s well-formed `headerPieces t`, and
`lex_pieces` reads them. This discharges the premise `hH` of `OneFuncText.lex_oneFuncText_of`.

**Bracketing at production fuel** (`sexpWatExec_oneFuncText`, `sexpWatFullExec_oneFuncText`).
Take any flat body: every instruction is `FlatAt 1`, and `Wat.renderInstrs` succeeds. Then the
production executable reader (`lexExec?` and `treesExec?` at their own fuel, then the full
byte-level reader) reads the module text as
```
doc [waxTypeTree t, listOf (waxFuncHead t ++ flatAtoms words is)]
```
That is the type field, then the function field: its head followed by the body's word atoms.
Bracketing is `brackets_elems` on `Proper` trees.

**Both families, from their actual native rendering**
(`sexpWatFullExec_renderModule_treeLowered`, `sexpWatFullExec_renderModule_ctreeLowered`).
Whatever text `Wat.renderModule .plain` produces for `treeLowered t e` or `ctreeLowered t c`,
the reader returns the existing family trees `waxTree t e` and `ctreeWaxTree t c`. These are
instances of the generic theorem, through `flatAtoms_optree` and `flatAtoms_ctree`.

**Scope: single-function modules of the two tree families.**
* The module is the shared single-function shape `oneFuncLowered t body`: one type field and
  one function, with the concrete common header.
* The body is flat. Every instruction is one line of plain words that fits at depth `1`.
* It is instantiated only at operator trees and constant trees.
* Nothing here covers other module shapes (more fields or functions, globals, imports),
  structured or wrapped instructions, or arbitrary Wax.

**Not claimed.** `Source.module?` / `parseSupported?` parsing of the tree, and name
resolution, are separate. This file ends at the S-expression.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Target
open Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat
open Silmaril.Formats.SExpEncoding.Wat.Render

/-- **The header lexer prefix property**, for both integer types. -/
theorem lex_headerText (t : Silmaril.Wasm.IntType) (R : Chars) (ts : List Tok) (N : Nat)
    (hR : ∀ m ≥ N, lexGo .core3 m R = some ts) :
    ∀ m ≥ N + (headerText t).length,
      lexGo .core3 m ((headerText t).toList ++ R) = some (headerToks t ++ ts) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncLex.lex_headerText t R ts N hR

/-- A flat body's module text lexes and brackets at the executable reader's own fuel. -/
theorem sexpWatExec_oneFuncText (t : Silmaril.Wasm.IntType) (words : TInstr → List String)
    (is : List TInstr) (h : ∀ i ∈ is, FlatAt 1 i (words i)) {s : String}
    (hs : Wat.renderInstrs is 1 = .ok s) :
    sexpWatExec? .core3 (oneFuncText t s) =
      some (doc [waxTypeTree t, listOf (waxFuncHead t ++ flatAtoms words is)]) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncLex.sexpWatExec_oneFuncText t words is h hs

/-- The same, through the full production reader. -/
theorem sexpWatFullExec_oneFuncText (t : Silmaril.Wasm.IntType) (words : TInstr → List String)
    (is : List TInstr) (h : ∀ i ∈ is, FlatAt 1 i (words i)) {s : String}
    (hs : Wat.renderInstrs is 1 = .ok s) :
    sexpWatFullExec? .core3 (oneFuncText t s) =
      some (doc [waxTypeTree t, listOf (waxFuncHead t ++ flatAtoms words is)]) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncLex.sexpWatFullExec_oneFuncText t words is h hs

/-- An operator tree's native rendering reads back as its tree. -/
theorem sexpWatFullExec_renderModule_treeLowered (t : Silmaril.Wasm.IntType) (e : OpTree)
    {txt : String} (h : Wat.renderModule .plain (treeLowered t e) = .ok txt) :
    sexpWatFullExec? .core3 txt = some (waxTree t e) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncLex.sexpWatFullExec_renderModule_treeLowered t e h

/-- A constant tree's native rendering reads back as its tree. -/
theorem sexpWatFullExec_renderModule_ctreeLowered (t : Silmaril.Wasm.IntType) (c : CTree t)
    {txt : String} (h : Wat.renderModule .plain (ctreeLowered t c) = .ok txt) :
    sexpWatFullExec? .core3 txt = some (ctreeWaxTree t c) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncLex.sexpWatFullExec_renderModule_ctreeLowered t c h

end Silmaril.Wasm.Wax.Full.Decompile.Param
