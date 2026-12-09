module

public import Silmaril.Wasm.Wax.Full.LexInt.Call.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.RunSeg.Thms
public import Silmaril.Wasm.Wax.Full.Render.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ArgListParse.Thms
import Silmaril.Proofs.Wasm.Wax.Full.LexInt.Call

/-! # Render → lex for generated names and nested direct calls

For every `GenCall` `g` (locals `x_k` with any index `k`, and calls `f_j(a₁, …, aₙ)` of any index
`j`, any arity including `0`, and any nesting):

* `render_gen`: production `Render.expr n p` prints `g.wax` as exactly `g.text`, at any
  indentation `n` and any level `p ≤ pPostfix`. Arguments are printed at the argument level and
  separated by `", "`. A call is never parenthesized at these levels.
* `seg_gen`: wherever `g.text` occurs in a decoded source, followed by a `CallFollow` scalar (a
  space, `)`, `,` or `;`), production `Lex.run` reads it as one run segment of kinds `g.kinds`:
  * one `.ident` token for each `f_j` and `x_k` (no keyword or operator spelling starts with
    `f_` or `x_`, so none is longer);
  * `(`, then the arguments' kinds separated by `,` (the following space is trivia), then `)`.
  The step count is existential, as in `RunSeg`.
* `seg_args`: the argument run `a₁, …, aₙ` followed by `)`.

**Consumer.** `expr_call_vars` and `expr_call_nil` connect the flat cases `f_j(x_k, x_k', …)` and
`f_j()` to the production parser cursor, #8777's `ArgListParse.expr_call_idents` and
`expr_call_nil`. Suppose the token kinds at a cursor are `g.kinds`, followed by a level-zero stop
(`;`, a closing delimiter or `,`). Then production `Parse.expr` consumes exactly the call and
returns `g.wax` up to locations.

Scope: render and lex of this call syntax, plus the flat-call parse. Other argument shapes
(literals, operators) and nested-call parsing are not covered here. There is no module, lowering
or elaboration claim.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.LexInt

open Silmaril.Wasm.Wax.Full

/-- **Render** a generated call. -/
theorem render_gen (n : Nat) (g : GenCall) (p : Nat) (hp : p ≤ Render.pPostfix) :
    Render.expr n p g.wax = .ok (String.ofList g.text) :=
  Proofs.Wasm.Wax.Full.LexInt.Call.render_gen n g p hp

/-- **Lex** a generated call, followed by a `CallFollow` scalar. -/
theorem seg_gen (g : GenCall) {src : LexSource} {pre post : List Char} {c : Char}
    (h : src.chars.toList = pre ++ g.text ++ c :: post) (hc : CallFollow c) :
    ∃ n, RunSeg src pre.length (pre.length + g.text.length) n g.kinds :=
  Proofs.Wasm.Wax.Full.LexInt.Call.seg_gen g h hc

/-- **Lex** an argument run followed by `)`. -/
theorem seg_args (as : List GenCall) {src : LexSource} {pre post : List Char}
    (h : src.chars.toList = pre ++ GenCall.argsText as ++ ')' :: post) :
    ∃ n, RunSeg src pre.length (pre.length + (GenCall.argsText as).length) n
      (GenCall.argsKinds as) :=
  Proofs.Wasm.Wax.Full.LexInt.Call.seg_args as h

/-- **Parse** a flat generated call `f_j(x_k, …)` from its kinds, before a level-zero stop. -/
theorem expr_call_vars {ts : Array LToken} {m mp i j k : Nat} {ks : List Nat} {u : Token}
    {r : List Token}
    (h : (Fragment.ParseGrammar.Proofs.GL.KL ts).drop i =
      (GenCall.call j ((k :: ks).map GenCall.var)).kinds ++ u :: r)
    (hu : Decompile.Param.Stops 0 u) :
    ∃ e, Fragment.ParseGrammar.Proofs.GL.frun (Parse.expr ts (m + 5) mp false) i =
        .ok ((e, .call), i + (GenCall.call j ((k :: ks).map GenCall.var)).kinds.length) ∧
      relocInstr Loc.dummy e = (GenCall.call j ((k :: ks).map GenCall.var)).wax :=
  Proofs.Wasm.Wax.Full.LexInt.Call.expr_call_vars h hu

/-- **Parse** a nullary generated call `f_j()` from its kinds, before a level-zero stop. -/
theorem expr_call_nil {ts : Array LToken} {m mp i j : Nat} {u : Token} {r : List Token}
    (h : (Fragment.ParseGrammar.Proofs.GL.KL ts).drop i = (GenCall.call j []).kinds ++ u :: r)
    (hu : Decompile.Param.Stops 0 u) :
    ∃ e, Fragment.ParseGrammar.Proofs.GL.frun (Parse.expr ts (m + 3) mp false) i =
        .ok ((e, .call), i + (GenCall.call j []).kinds.length) ∧
      relocInstr Loc.dummy e = (GenCall.call j []).wax :=
  Proofs.Wasm.Wax.Full.LexInt.Call.expr_call_nil h hu

end Silmaril.Wasm.Wax.Full.LexInt
