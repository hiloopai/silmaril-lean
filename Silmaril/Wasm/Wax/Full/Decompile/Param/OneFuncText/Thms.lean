module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OneFuncText.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PreLayout.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FlatLineLex.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeWaxText.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeWaxText.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOneFuncText

/-! # The exact native module layout around a body, for both tree families

**Layout, for any body** (`renderModule_oneFunc`): if `BodyFixed body` holds and the body is
nonempty, then Wax's native printer renders the shared single-function module as
```
Wat.renderModule .plain (oneFuncLowered t body) = (Wat.renderInstrs body 1).map (oneFuncText t)
```
That is, the common header `headerText t`, then the body exactly as the production
`renderInstrs` prints it at depth `1`, then the closing `)` line. If the body's layout fails,
the module's fails with the same error. There is no hypothesis on the body's lines. The
pre-layout stage is `PreLayout`'s identity. The header lines are `fieldLines` of the type field
and of the function head at depth `0`.

**Both families, through the common header** (`renderModule_treeLowered_flat`,
`renderModule_ctreeLowered_flat`): with `FlatLineLex`'s flat body, both renderings are
`oneFuncText t (flatBodyText body)`, with the same statement for each family. They agree with
the existing exact texts (`waxText_eq`, `ctreeWaxText_eq`).

**Lexing, with obligations explicit** (`lex_oneFuncText_of`): for a flat body, the production
lexer reads the module text as `H`, then the body's word atoms, then `)`. This is under an
**explicit header obligation** `hH`: that the lexer reads `headerText t`, followed by any
lexable rest, as `H` followed by the rest's tokens. The body part is `FlatLineLex`'s
`lex_renderInstrs_flat`, and the closing line is lexed here.

**Not claimed.** The header's lexing (`hH` stays a premise), bracketing of the whole document,
`Source.module?` / `parseSupported?` parsing, and name resolution of `$t_0`, `$f_0`, `$x_k`.
This is not a native read-back theorem.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Target
open Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat
open Silmaril.Formats.SExpEncoding.Wat.Render

/-- **Layout.** The shared module renders as the common header, the body's own rendering,
then `)`. -/
theorem renderModule_oneFunc (t : Silmaril.Wasm.IntType) {body : List TInstr}
    (h : BodyFixed body) (hne : body ≠ []) :
    Wat.renderModule .plain (oneFuncLowered t body) =
      (Wat.renderInstrs body 1).map (oneFuncText t) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncText.renderModule_oneFunc t h hne

theorem renderModule_treeLowered_flat (t : Silmaril.Wasm.IntType) (e : OpTree) :
    Wat.renderModule .plain (treeLowered t e) = .ok (oneFuncText t (flatBodyText (e.tcode t))) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncText.renderModule_treeLowered_flat t e

theorem renderModule_ctreeLowered_flat (t : Silmaril.Wasm.IntType) (c : CTree t) :
    Wat.renderModule .plain (ctreeLowered t c) = .ok (oneFuncText t (flatBodyText c.tcode)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncText.renderModule_ctreeLowered_flat t c

theorem waxText_eq_oneFuncText (t : Silmaril.Wasm.IntType) (e : OpTree) :
    waxText t e = oneFuncText t (flatBodyText (e.tcode t)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncText.waxText_eq t e

theorem ctreeWaxText_eq_oneFuncText (t : Silmaril.Wasm.IntType) (c : CTree t) :
    ctreeWaxText t c = oneFuncText t (flatBodyText c.tcode) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncText.ctreeWaxText_eq t c

/-- **Lexing**, under the explicit header obligation `hH`. -/
theorem lex_oneFuncText_of (t : Silmaril.Wasm.IntType) (words : TInstr → List String)
    (is : List TInstr) (h : ∀ i ∈ is, FlatAt 1 i (words i)) {s : String}
    (hs : Wat.renderInstrs is 1 = .ok s) (H : List Tok) (M : Nat)
    (hH : ∀ (R : Chars) (ts : List Tok) (N : Nat), (∀ m ≥ N, lexGo .core3 m R = some ts) →
      ∀ m ≥ N + M, lexGo .core3 m ((headerText t).toList ++ R) = some (H ++ ts)) :
    ∀ m ≥ 3 + s.length + M, lexGo .core3 m (oneFuncText t s).toList =
      some (H ++ (elemToks (flatAtoms words is) ++ [.rp])) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OneFuncText.lex_oneFuncText_of t words is h hs H M hH

end Silmaril.Wasm.Wax.Full.Decompile.Param
