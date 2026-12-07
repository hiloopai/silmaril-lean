module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreeRead.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreeParse.Thms
public import Silmaril.Wasm.Wax.Full.LexInt.RunSeg.Thms
public import Silmaril.Wasm.Wax.Full.Lex.Defs
public import Silmaril.Wasm.Wax.Full.Render.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreeRead

/-! # One constant tree with direct calls: production render, lex and parse

These cover the `KTree` expressions of #8720, at every integer type and for every tree.

* **Render** (`render_ktree`): production `Render.expr n p` prints `KTree.wax c` as exactly
  `KTree.text p c`, at any indentation `n` and any level `p`.
* **Lex** (`seg_ktree`): wherever `KTree.text p c` occurs in a decoded source, followed by a
  `KTreeFollow` scalar, production `Lex.run` reads it as one run segment of kinds `ktreeKinds p c`
  (#9104's token model). The follower is explicit: a space, `)`, `.`, `;`, or the argument
  separator `,`. `.` is allowed only when the text does not end in the digit of an unparenthesized
  literal (`ktreeEndsDigit`), because `5.` lexes as a float.
* **Read back** (`readback_ktree`): for every level `p ≤ Render.pPostfix`, every indentation `n`
  and every fuel offset `m`, there are a text `s` and tokens `ts` such that:
  - production `Render.expr n p (KTree.wax c)` succeeds with `s`. This is proved, not assumed;
  - production `lex` of `s ++ ";\n"` succeeds with `ts`, of kinds `ktreeKinds p c ++ [;, eof]`;
  - production `Parse.expr ts (m + 16 * c.ksize + 16) p false`, run from cursor `0`, consumes
    exactly `(ktreeKinds p c).length` tokens (up to the `;`) and returns `KTree.wax c` up to
    locations, with kind `.plain` or `.call`.

  The terminator is `;` then a newline. The lexer lemma library builds every token step with
  a following scalar (`RunSeg`), and the newline gives the `;` one before the end of input.

**How.** Render and lex are new inductions over `KTree`. They reuse the merged constant-tree and
generated-call lemmas: `CTreeRender`, `Lit`, the `LexInt.OpTree` token segments,
`LexInt.CTree.seg_recv`, and `LexInt.Call`'s name, `,` and `)` segments. Parsing is #9118's
`KTreeParse.expr_ktreeKinds`.

**Scope.** A single expression only. There is no claim about the multi-function module
(`ktreesAst`), statements beyond the `;` terminator, bytes, or lowering.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.KTreeRead

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-- **Render** a constant tree with direct calls. -/
theorem render_ktree (n : Nat) {t : Silmaril.Wasm.IntType} (c : KTree t) (p : Nat) :
    Render.expr n p c.wax = .ok (String.ofList (c.text p)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreeRender.render_ktree n c p

/-- **Lex** a constant tree with direct calls, before a `KTreeFollow` scalar. -/
theorem seg_ktree {t : Silmaril.Wasm.IntType} (c : KTree t) (p : Nat) {src : LexSource}
    {pre post : List Char} {ch : Char} (h : src.chars.toList = pre ++ c.text p ++ ch :: post)
    (hc : KTreeFollow p c ch) :
    ∃ n, RunSeg src pre.length (pre.length + (c.text p).length) n (ktreeKinds p c) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreeLex.seg_ktree c p h hc

/-- **Render, lex and parse one constant tree with direct calls**, with no assumption on the
render. -/
theorem readback_ktree {t : Silmaril.Wasm.IntType} (c : KTree t) (p : Nat)
    (hp : p ≤ Render.pPostfix) (n m : Nat) :
    ∃ s ts, Render.expr n p c.wax = .ok s ∧ lex (s ++ ";\n").toUTF8 = .ok ts ∧
      ts.toList.map (·.tok) = ktreeKinds p c ++ [.semi, .eof] ∧
      ∃ x k, (Parse.expr ts (m + 16 * c.ksize + 16) p false).run 0 =
          .ok ((x, k), (ktreeKinds p c).length) ∧
        relocInstr Loc.dummy x = c.wax ∧ (k = .plain ∨ k = .call) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.KTreeRead.readback c p hp n m

end Silmaril.Wasm.Wax.Full.Decompile.Param.KTreeRead
